Require Import bedrock2.NotationsCustomEntry.

Import Syntax BinInt String List.ListNotations.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope list_scope.
From coqutil.Word Require Import Interface Properties.

From bedrock2 Require Import WeakestPrecondition WeakestPreconditionProperties
  Syntax Semantics BasicC64Semantics ProgramLogic Scalars Array Loops ZnWords.
From bedrock2.Map Require Import Separation SeparationLogic.
Require Import coqutil.Map.Interface.


From coqutil.Tactics Require Import Tactics letexists eabstract.
From Coq Require Import ZArith.
From coqutil.Z Require Import div_mod_to_equations Lia.
From Coq.Program Require Import Tactics.

Require Import Crypto.Arithmetic.WordByWordMontgomery.
Import Markers.

Require Import Crypto.Util.ZUtil.Modulo.PullPush.
Require Import Crypto.Util.ZUtil.Tactics.PullPush.Modulo.



Section WithParameters.

  Import List coqutil.Datatypes.List.
  Import WordByWordMontgomery.

  Context {prime: Z} (r := 64) {ri : Z}.
  Context {ri_correct: (ri * 2^r) mod prime = 1} {prime_reasonable: 1 < prime}.
  (* prime is the modulus; r is the word size; ri is the inverse of 2^r mod prime *)

  Local Notation "m =* P" := ((P%sep) m) (at level 70, only parsing) (* experiment*).

  (* redc_alt ought to take in small arrays A and B, and output an array S *)
  (* S should be small, and should evaluate mod the prime to the same thing as
     A * B * ri *)

  Instance spec_of_redc_alt : spec_of "redc_alt" :=
    fnspec! "redc_alt" Astart Bstart Sstart len / A (aval: Z) B (bval: Z) S R,
    { requires t m :=
        m =* array scalar (word.of_Z 8) Astart A *
                  array scalar (word.of_Z 8) Bstart B *
                  array scalar (word.of_Z 8) Sstart S * R /\
        word.unsigned len = Z.of_nat (List.length A)  /\
        word.unsigned len = Z.of_nat (List.length B)  /\
        word.unsigned len = Z.of_nat (List.length S) /\
        @eval r (Z.to_nat (word.unsigned len)) (List.map word.unsigned A) = aval /\
        @eval r (Z.to_nat (word.unsigned len)) (List.map word.unsigned B) = bval;
      ensures t' m' :=  t=t' /\ exists S',
          m' =*
             array scalar (word.of_Z 8) Astart A *
             array scalar (word.of_Z 8) Bstart B *
            array scalar (word.of_Z 8) Sstart S' * R /\
          ( aval * bval * ri^(word.unsigned len) ) mod prime =
            @eval r (Z.to_nat (word.unsigned len)) (List.map word.unsigned S') mod prime
    }.

  (* redc_step ought to take in small arrays B and S, and value a, and output an array S' *)
  (* S' should be small, and should eval to the same as (a * B + S) * ri modulo the prime *)

  Instance spec_of_redc_step : spec_of "redc_step" :=
    fnspec! "redc_step" a Bstart Sstart len / B (bval: Z) S (sval: Z) R,
      { requires t m :=
          m =* array scalar (word.of_Z 8) Bstart B *
                    array scalar (word.of_Z 8) Sstart S * R /\
          word.unsigned len = Z.of_nat (List.length B) /\
          word.unsigned len = Z.of_nat (List.length S) /\
          @eval r (Z.to_nat (word.unsigned len)) (List.map word.unsigned B) = bval /\
          @eval r (Z.to_nat (word.unsigned len)) (List.map word.unsigned S) = sval;
        ensures t' m' := t=t' /\ exists S',
            m' =* array scalar (word.of_Z 8) Bstart B *
              array scalar (word.of_Z 8) Sstart S' * R /\
              word.unsigned len = Z.of_nat (List.length S') /\
              ((word.unsigned a) * bval + sval) * ri mod prime =
                @eval r (Z.to_nat (word.unsigned len)) (List.map word.unsigned S') mod prime
      }.

  Definition redc_alt :=
    func! (Astart, Bstart, Sstart, len) {
    i = $0;
    while (i < len) {
         store(Sstart + $8*i, $0);
         i = i + $1
      };
    i = $0;
    while (i < len) {
         redc_step ( load(Astart + $8*i), Bstart, Sstart, len );
          i = i + $1
      }
    }.

  Import Coq.Lists.List.

  Let zeros (n: Z) :=
        repeat (@word.of_Z _ word 0) (Z.to_nat n).

  Theorem eval_firstn:
    forall modulus depth number,
      @Core.Positional.eval (UniformWeight.uweight modulus) depth number = @Core.Positional.eval (UniformWeight.uweight modulus) depth (firstn depth number) .
    Proof.
      intros. cbv [Core.Positional.eval Core.Positional.to_associational Core.Associational.eval].
      rewrite combine_firstn_l. rewrite map_length. rewrite seq_length. reflexivity.
    Qed.

    Theorem eval_single:
      forall modulus x,
        Core.Positional.eval (UniformWeight.uweight modulus) (length [x]) [x] = x.
    Proof.
      intros. cbv [length].
      cbv [Core.Positional.eval Core.Positional.to_associational Core.Associational.eval].
      cbv [seq map UniformWeight.uweight ModOps.weight]. simpl.
      rewrite Z.mul_0_r. rewrite Zdiv_0_l. replace (-0) with 0 by Lia.lia.
      rewrite Z.pow_0_r. Lia.lia.
    Qed.

  Theorem eval_one_further:
    forall modulus depth number,  Z.of_nat (length number) > Z.of_nat depth -> 0 <= modulus ->
                                  @eval modulus (depth + 1) number =
                                  @eval modulus depth number + ((2 ^ modulus) ^ Z.of_nat depth) * hd 0 (skipn depth number).
  Proof.
    intros. cbv [eval].
    assert ((firstn depth number ++ skipn depth number) = number) by (apply firstn_skipn).
    destruct (skipn depth number) as [|new junk].
    - assert (length (firstn depth number ++ []) = length number) by (rewrite H1; reflexivity).
      rewrite app_length in H2. simpl in H2. assert ((length (firstn depth number)) <= depth)%nat by apply firstn_le_length. Lia.lia.
    - cbv [hd]. replace (Core.Positional.eval (UniformWeight.uweight modulus) (depth + 1) number) with (Core.Positional.eval (UniformWeight.uweight modulus) (depth + 1) (firstn depth number ++ [new])).
      2: {
        symmetry. rewrite eval_firstn. rewrite <- H1.
        replace (firstn (depth + 1) (firstn depth number ++ new :: junk)) with (firstn depth (firstn depth number ++ new :: junk) ++ [new]).
        1: { reflexivity. }
        replace (depth + 1)%nat with (S depth) by Lia.lia.
        rewrite <- firstn_nth with (d := 0).
        2: { rewrite app_length. replace (length (firstn depth number)) with depth.
             - assert (length (new::junk) = S (length junk)) by apply ListUtil.cons_length. Lia.lia.
             - rewrite ListUtil.List.firstn_length_le; Lia.lia.
        }
        f_equal. assert (depth = length (firstn depth number)) by (rewrite ListUtil.List.firstn_length_le; Lia.lia).
        remember (firstn depth number) as plz_dont_rewrite_me.
        rewrite H2. rewrite nth_middle. reflexivity.
      }
      rewrite UniformWeight.uweight_eval_app with (n := depth).
      + rewrite <- eval_firstn. f_equal. rewrite eval_single. f_equal.
        cbv [UniformWeight.uweight ModOps.weight]. rewrite Z.div_1_r.
        rewrite <- Z.pow_mul_r; try Lia.lia.
        f_equal. Lia.lia.
    + Lia.lia.
    + rewrite ListUtil.List.firstn_length_le; Lia.lia.
    + reflexivity.
 Qed.

  (* NOTE: this file used to contain a theorem [array_small] claiming that a single
     [array scalar (word.of_Z 8) start arr] in memory already forces
     [Z.of_nat (length arr) * 8 < 2 ^ 64].  That statement is FALSE: a list [arr] of
     2^61 words occupies exactly 2^61 * 8 = 2^64 bytes, i.e. it tiles the whole
     64-bit address space exactly once, with no overlap at all, so the
     separation-logic hypothesis is satisfiable (take R := emp True and m the total
     memory) while the conclusion 2^64 < 2^64 is false.  It is refuted formally in
     [array_small_is_false] below.  What is true of a single array is the tight bound
     [array_small_le] ([<=], not [<]); to get the strict bound one needs a second,
     disjoint, nonempty array in the same memory, which is [array_small_strict]. *)

  (* Two [scalar]s whose base addresses are less than 8 bytes apart both claim the
     byte at the higher of the two addresses, so they cannot occupy disjoint pieces
     of a single memory. *)
  Lemma scalar_nonaliasing_offset :
    forall a b x y (Rr : mem -> Prop) (mm : mem),
      word.unsigned (word.sub b a) < 8 ->
      ~ (mm =* scalar a x * scalar b y * Rr).
  Proof.
    intros a b x y Rr mm Hoff HH.
    destruct HH as (m1 & m2 & Hs & H1 & _).
    destruct H1 as (ma & mb & Hs2 & Ha & Hb).
    cbv [scalar truncated_word truncated_scalar sepclause_of_map] in Ha, Hb.
    subst.
    destruct Hs2 as (_ & Hd).
    assert (Hbp : bytes_per (width:=64) access_size.word = 8%nat) by reflexivity.
    assert (Hne : forall z k, 0 <= k < 8 -> exists c,
                 nth_error (LittleEndianList.le_split
                              (bytes_per (width:=64) access_size.word) z)
                   (Z.to_nat k) = Some c).
    { intros z k Hk. destruct (nth_error _ (Z.to_nat k)) eqn:E; eauto.
      apply nth_error_None in E.
      rewrite LittleEndianList.length_le_split, Hbp in E. Lia.lia. }
    destruct (Hne (word.unsigned x) (word.unsigned (word.sub b a))
                ltac:(pose proof (word.unsigned_range (word.sub b a)); Lia.lia))
      as (bx & Ex).
    destruct (Hne (word.unsigned y) 0 ltac:(Lia.lia)) as (byy & Ey).
    eapply Hd with (k:=b) (v1:=bx) (v2:=byy); rewrite map.get_of_list_word_at.
    - exact Ex.
    - rewrite word.unsigned_sub, Z.sub_diag; cbv [word.wrap];
        rewrite Z.mod_0_l by (vm_compute; discriminate); exact Ey.
  Qed.

  Lemma scalar_nonaliasing :
    forall a x y (Rr : mem -> Prop) (mm : mem),
      ~ (mm =* scalar a x * scalar a y * Rr).
  Proof.
    intros a x y Rr mm. apply scalar_nonaliasing_offset.
    rewrite word.unsigned_sub, Z.sub_diag. cbv [word.wrap].
    rewrite Z.mod_0_l by (vm_compute; discriminate). Lia.lia.
  Qed.

  (* The provable, tight version of the single-array footprint bound. *)
  Theorem array_small_le:
    forall start arr R m,
      m =* array scalar (word.of_Z 8) start arr * R  ->
      Z.of_nat (@length (@word.rep 64 word) arr) * 8 <= 2 ^ 64.
  Proof.
    intros start arr R m H.
    destruct (Z.leb_spec (Z.of_nat (length arr) * 8) (2 ^ 64)) as [Hb|Hb];
      [ exact Hb | exfalso ].
    assert (Hid : Z.of_nat (Z.to_nat (2 ^ 61)) = 2 ^ 61)
      by (rewrite Z2Nat.id; [reflexivity | Lia.lia]).
    assert (Hp : 2 ^ 64 = 8 * 2 ^ 61) by reflexivity.
    assert (Hlen : (Z.to_nat (2 ^ 61) < length arr)%nat) by Lia.lia.
    case (@nth_split _ (Z.to_nat (2 ^ 61)) arr (word.of_Z 0) Hlen) as (xs & ys & E & L).
    rewrite E in H.
    seprewrite_in @array_append H.
    assert (H8 : word.unsigned (word.of_Z 8 : @word.rep 64 word) = 8)
      by (rewrite word.unsigned_of_Z; reflexivity).
    rewrite L, Hid, H8 in H.
    assert (Hz : (word.of_Z (8 * 2 ^ 61) : @word.rep 64 word) = word.of_Z 0)
      by (apply word.unsigned_inj; rewrite !word.unsigned_of_Z; reflexivity).
    rewrite Hz, word.add_0_r in H.
    assert (H61pos : 0 < 2 ^ 61) by (apply Z.pow_pos_nonneg; Lia.lia).
    destruct xs as [|x0 xs']; [ cbn [Datatypes.length] in L; Lia.lia | ].
    cbn [array] in H.
    eapply scalar_nonaliasing.
    ecancel_assumption.
  Qed.

  (* The strict version of the (false) [array_small]: as soon as a *second*,
     disjoint, nonempty array shares the memory, the first array can no longer tile
     the whole address space, so its footprint bound becomes strict.

     Proof sketch: [array_small_le] already gives [<=], so the only case to rule out
     is [length arr * 8 = 2 ^ 64], i.e. [length arr = 2 ^ 61].  Then, writing
     [d = word.unsigned (start2 - start)], the [d / 8]-th element of [arr] sits at
     address [start + 8 * (d / 8)], which is within [d mod 8 < 8] bytes below
     [start2], where the head of [arr2] sits; the two scalars therefore overlap,
     contradicting disjointness ([scalar_nonaliasing_offset]). *)
  Theorem array_small_strict:
    forall start arr start2 arr2 R m,
      m =* array scalar (word.of_Z 8) start arr *
           array scalar (word.of_Z 8) start2 arr2 * R ->
      (0 < length arr2)%nat ->
      Z.of_nat (@length (@word.rep 64 word) arr) * 8 < 2 ^ 64.
  Proof.
    intros start arr start2 arr2 R m H Hne2.
    assert (Hp : 2 ^ 64 = 8 * 2 ^ 61) by reflexivity.
    assert (Hle : Z.of_nat (length arr) * 8 <= 2 ^ 64)
      by (eapply array_small_le with (m := m) (start := start); ecancel_assumption).
    assert (Hcase : Z.of_nat (length arr) * 8 < 2 ^ 64
                    \/ Z.of_nat (length arr) * 8 = 2 ^ 64) by Lia.lia.
    destruct Hcase as [Hlt | Heq]; [ exact Hlt | exfalso ].
    (* [arr] tiles the whole address space, so it covers [start2] as well. *)
    assert (Hdec : exists q rr, word.unsigned (word.sub start2 start) = 8 * q + rr
                                /\ 0 <= rr < 8 /\ 0 <= q < 2 ^ 61).
    { exists (word.unsigned (word.sub start2 start) / 8),
        (word.unsigned (word.sub start2 start) mod 8).
      pose proof (word.unsigned_range (word.sub start2 start)).
      pose proof (Z.div_mod (word.unsigned (word.sub start2 start)) 8
                    ltac:(Lia.lia)).
      pose proof (Z.mod_pos_bound (word.unsigned (word.sub start2 start)) 8
                    ltac:(Lia.lia)).
      repeat split; Lia.lia. }
    destruct Hdec as (q & rr & Hqrr & Hrr & Hqr).
    assert (Hlen : (Z.to_nat q < length arr)%nat) by Lia.lia.
    case (@nth_split _ (Z.to_nat q) arr (word.of_Z 0) Hlen) as (xs & ys & E & L).
    rewrite E in H.
    seprewrite_in @array_append H.
    assert (H8 : word.unsigned (word.of_Z 8 : @word.rep 64 word) = 8)
      by (rewrite word.unsigned_of_Z; reflexivity).
    assert (Hid : Z.of_nat (Z.to_nat q) = q) by (rewrite Z2Nat.id; Lia.lia).
    rewrite L, Hid, H8 in H.
    destruct arr2 as [|y0 arr2']; [ cbn [Datatypes.length] in Hne2; Lia.lia | ].
    cbn [array] in H.
    eapply scalar_nonaliasing_offset with
      (a := word.add start (word.of_Z (8 * q))) (b := start2).
    - replace (word.sub start2 (word.add start (word.of_Z (8 * q))))
        with (word.sub (word.sub start2 start) (word.of_Z (8 * q))) by ring.
      rewrite word.unsigned_sub, word.unsigned_of_Z. cbv [word.wrap].
      rewrite (Z.mod_small (8 * q) (2 ^ 64)) by Lia.lia.
      rewrite Hqrr.
      replace (8 * q + rr - 8 * q) with rr by ring.
      rewrite Z.mod_small by Lia.lia. Lia.lia.
    - ecancel_assumption.
  Qed.

  (* Documents why the ORIGINAL [array_small] was wrong (regression guard): the
     statement it made about a single array is refutable, at the boundary case
     length arr = 2^61. *)
  Theorem array_small_is_false :
    ~ (forall start arr R m,
          m =* array scalar (word.of_Z 8) start arr * R  ->
          Z.of_nat (@length (@word.rep 64 word) arr) * 8 < 2 ^ 64).
  Proof.
    pose (f := fun v : @word.rep 64 word =>
                 LittleEndianList.le_split 8 (word.unsigned v)).
    assert (FLv : forall v, length (f v) = 8%nat)
      by (intros; subst f; cbn beta; apply LittleEndianList.length_le_split).
    assert (FL : forall vs, length (flat_map f vs) = (8 * length vs)%nat).
    { induction vs as [|v vs IH]; cbn [flat_map length]; [reflexivity|].
      rewrite length_app, IH, FLv. Lia.lia. }
    (* Any list of words whose byte footprint fits in the address space really does
       have a memory satisfying its [array scalar] predicate. *)
    assert (SAT : forall (vs : list (@word.rep 64 word)) (a : @word.rep 64 word),
               Z.of_nat (length vs) * 8 <= 2 ^ 64 ->
               array scalar (word.of_Z 8) a vs
                     (map.of_list_word_at a (flat_map f vs))).
    { induction vs as [|v vs IH]; intros a Hlen.
      - cbn [array flat_map]. rewrite map.of_list_word_nil. cbv [emp]. auto.
      - cbn [array flat_map] in *.
        assert (Hl : Z.of_nat (length (f v)) = 8) by (rewrite FLv; reflexivity).
        assert (Ht : Z.of_nat (length (f v)) + Z.of_nat (length (flat_map f vs)) <= 2 ^ 64)
          by (rewrite FLv, FL; cbn [length] in Hlen; Lia.lia).
        specialize (IH (word.add a (word.of_Z 8)) ltac:(cbn [length] in Hlen; Lia.lia)).
        pose proof (proj1 ((sep_eq_of_list_word_at_app a (f v) (flat_map f vs) 8 Hl Ht)
                             ((f v ++ flat_map f vs)$@a)) eq_refl) as Hfwd.
        destruct Hfwd as (m1 & m2 & Hsp & Hm1 & Hm2).
        cbv [sepclause_of_map] in Hm1, Hm2. subst m1 m2.
        eexists _, _. split; [exact Hsp | split ].
        + cbv [scalar truncated_word truncated_scalar sepclause_of_map].
          subst f. cbn beta. reflexivity.
        + exact IH. }
    intros HH.
    pose (arr := repeat (word.of_Z 0 : @word.rep 64 word) (Z.to_nat (2 ^ 61))).
    assert (Hla : Z.of_nat (length arr) = 2 ^ 61)
      by (subst arr; rewrite repeat_length, Z2Nat.id by Lia.lia; reflexivity).
    specialize (HH (word.of_Z 0) arr (emp True) ((flat_map f arr)$@(word.of_Z 0))).
    rewrite Hla in HH.
    assert (Hpow : 2 ^ 61 * 8 = 2 ^ 64) by reflexivity.
    rewrite Hpow in HH.
    apply (Z.lt_irrefl (2 ^ 64)). apply HH.
    apply (proj2 ((sep_emp_True_r _) _)).
    apply SAT. Lia.lia.
  Qed.

  Local Ltac no_call :=
    lazymatch goal with
    | |- Semantics.call _ _ _ _ _ _ => fail
    | |- _ => idtac
    end.

  Local Ltac original_eexists := eexists.
  Local Tactic Notation "eexists" := no_call; original_eexists.

 Theorem redc_alt_ok :
      program_logic_goal_for_function! redc_alt.
 Proof.
   repeat straightline.
      (*after the first loop, our output array is full of zeros*)
      refine ( tailrec (HList.polymorphic_list.cons _ (HList.polymorphic_list.cons _ (HList.polymorphic_list.cons _ (HList.polymorphic_list.cons _ (HList.polymorphic_list.cons _ (HList.polymorphic_list.cons _ (HList.polymorphic_list.cons _ (HList.polymorphic_list.cons _ HList.polymorphic_list.nil))))))))
               ("Astart":: "Bstart" :: "Sstart" :: "len" :: "i" :: nil)
               (fun l A aval B bval S Ra Rb R t m Astart Bstart Sstart len i => PrimitivePair.pair.mk
                                    (m =* array scalar (word.of_Z 8) (word.add Sstart (word.mul (word.of_Z 8) i)) S * R /\
                                       word.unsigned len - word.unsigned i = Z.of_nat (List.length S) /\


                                    l = List.length S )
                                    (fun t' m' Astart' Bstart' Sstart' len' i' =>
                                       (
                                     t = t' /\ Astart = Astart' /\ Bstart = Bstart' /\ Sstart = Sstart' /\ len = len' /\
                                     m' =* array scalar (word.of_Z 8) (word.add Sstart (word.mul (word.of_Z 8) i)) (zeros (word.unsigned len - word.unsigned i)) * R
                                     )
                                    )
               )
               lt _ _ _ _ _ _ _ _ _ _ _ _ _);
        cbn [reconstruct map.putmany_of_list HList.tuple.to_list
         HList.hlist.foralls HList.tuple.foralls
         HList.hlist.existss HList.tuple.existss
         HList.hlist.apply  HList.tuple.apply
         HList.hlist
         List.repeat Datatypes.length
         HList.polymorphic_list.repeat HList.polymorphic_list.length
         PrimitivePair.pair._1 PrimitivePair.pair._2] in *.

      { repeat straightline. }
      { exact Wf_nat.lt_wf. }
      { repeat straightline.
        subst i.
        replace (word.add Sstart (word.mul (word.of_Z 8) (word.of_Z 0))) with (Sstart) by ring.
        repeat split; try eauto.
        - ecancel_assumption.
        - rewrite word.unsigned_of_Z_0. Lia.lia. }

      { repeat straightline.
        (* Backwards compatibility: on Rocq < 9.3 (before rocq-prover/rocq#22182),
           [repeat straightline] cannot make progress on the loop-invariant goal
           [Markers.unique (Markers.left _)] (its [unshelve]-based case fails when
           an evar on the shelf gets restricted), so we do the corresponding steps
           manually.  On Rocq >= 9.3 the automation already went past this goal,
           making this a no-op; it can be removed once Rocq < 9.3 support is
           dropped. *)
        all: try lazymatch goal with
             | |- Markers.unique (Markers.left _) =>
               eexists; split; [ repeat straightline | repeat straightline; split ]
             end.
        (* On Rocq >= 9.3 (rocq-prover/rocq#22182), the loop-condition witness is
           introduced by [letexists] (inside [straightline]) as a context-local
           definition [br := if word.ltu ... then ... else ...] which hypotheses
           mention by name, whereas on Rocq < 9.3 it is a plain evar whose
           instantiation leaves the conditional inlined in the hypotheses.  The
           [destruct (word.ltu ...)]/[rewrite ... in H*] steps below need the
           inlined form, so inline the definition; no-op on Rocq < 9.3. *)
        all: try match goal with
             | br := (if word.ltu _ _ then _ else _) |- _ => unfold br in *; try clear br
             end.

        (*loop exits properly*)
        2: {
          repeat straightline; repeat split.
          rename x3 into S'; rename x9 into Sstart'; rename x10 into len'; rename x11 into i'; rename x6 into R'.

          destruct (word.ltu i' len') eqn: Hbreak.
          - rewrite word.unsigned_of_Z_1 in H8; try inversion H8; clear H8.
          - destruct (length S') eqn: HS.
          (*length cannot be nonzero*)
          2: { rewrite word.unsigned_ltu in Hbreak. Lia.lia. }
          (*if length is zero, all arrays are the same*)
          cbv [Z.of_nat] in H7. rewrite H7; clear H7 Hbreak.
          apply ListUtil.length0_nil in HS.
          subst S'. apply H6.
        }


        (*loop body is good*)
        repeat straightline.
        rename x3 into S'; rename x9 into Sstart'; rename x10 into len'; rename x11 into i'; rename x6 into R'.
        destruct S'.
        - cbv [length Z.of_nat] in H7.
          destruct (word.ltu i' len') eqn: Hbreak; try (rewrite word.unsigned_of_Z_0 in H8; exfalso; apply H8; trivial).
          rewrite word.unsigned_ltu in Hbreak. Lia.lia.
        - cbn [array] in H6. repeat straightline.
          repeat split; try trivial. exists (S'). repeat split; try trivial. exists ( (scalar (word.add Sstart' (word.mul (word.of_Z 8) i')) (word.of_Z 0)) * R')%sep. exists (length S').
          repeat split; subst v0 a.
          all: try (repeat (destruct H10 as [solver H10]; try assumption; clear solver)); subst i.
          + replace (word.mul (word.of_Z 8) (word.add i' (word.of_Z 1))) with (word.add (word.mul (word.of_Z 8) i') (word.of_Z 8)) by ring. rewrite word.add_assoc. apply sep_comm. apply sep_assoc. ecancel_assumption.
          + destruct (word.unsigned i' + 1 <? 2^64) eqn: Hisize.
            2: { assert (2^64 - 1 <= word.unsigned i') by Lia.lia; clear Hisize.
                 assert (word.unsigned i' < 2^64) by apply word.unsigned_range.
                 assert (Hi': word.unsigned i' = 2^64 - 1) by Lia.lia; clear H10 H11.
                 assert (Hlen': word.unsigned len' < 2^64) by apply word.unsigned_range.
                 assert (Hneg: word.unsigned len' - word.unsigned i' < 1) by Lia.lia; clear Hi' Hlen'.
                 simpl in H7; simpl in Hneg. rewrite Zpos_P_of_succ_nat in H7.
                 assert (0 <= (Z.of_nat(length S'))) by apply Zle_0_nat.
                 Lia.lia.
            }

            rewrite word.unsigned_add. rewrite word.unsigned_of_Z_1. cbv [word.wrap].
            assert (Hsmall: (word.unsigned i' + 1) mod 2^64 = word.unsigned i' + 1).
            {  apply Z.mod_small. assert (0 <= word.unsigned i') by apply word.unsigned_range. Lia.lia. }
            rewrite Hsmall; clear Hisize Hsmall.

            simpl in H7; simpl. rewrite Zpos_P_of_succ_nat in H7.
            assert (0 <= (Z.of_nat(length S'))) by apply Zle_0_nat.
            Lia.lia.
          + subst v.  auto.
          + assert (Hhead: zeros (word.unsigned len' - word.unsigned i') = word.of_Z 0 :: zeros (word.unsigned len' - word.unsigned (word.add i' (word.of_Z 1))) ).
            {
            destruct (word.unsigned i' + 1 <? 2^64) eqn: Hisize.
            2: { assert (2^64 - 1 <= word.unsigned i') by Lia.lia; clear Hisize.
                 assert (word.unsigned i' < 2^64) by apply word.unsigned_range.
                 assert (Hi': word.unsigned i' = 2^64 - 1) by Lia.lia; clear H10 H11.
                 assert (Hlen': word.unsigned len' < 2^64) by apply word.unsigned_range.
                 assert (Hneg: word.unsigned len' - word.unsigned i' < 1) by Lia.lia; clear Hi' Hlen'.
                 simpl in H7; simpl in Hneg. rewrite Zpos_P_of_succ_nat in H7.
                 assert (0 <= (Z.of_nat(length S'))) by apply Zle_0_nat.
                 Lia.lia.
            }

            rewrite word.unsigned_add. rewrite word.unsigned_of_Z_1. cbv [word.wrap].
            assert (Hsmall: (word.unsigned i' + 1) mod 2^64 = word.unsigned i' + 1).
            {  apply Z.mod_small. assert (0 <= word.unsigned i') by apply word.unsigned_range. Lia.lia. }
            rewrite Hsmall; clear Hisize Hsmall.
            assert (Hpos: 0 <= word.unsigned len' - (word.unsigned i' + 1)). {
              simpl in H7; simpl. rewrite Zpos_P_of_succ_nat in H7.
              assert (0 <= (Z.of_nat(length S'))) by apply Zle_0_nat.
              Lia.lia.
            }
            replace (word.unsigned len' - word.unsigned i') with (Z.succ (word.unsigned len' - (word.unsigned i' + 1)) ) by Lia.lia.
            cbv [zeros]. rewrite Z2Nat.inj_succ; try assumption. cbn [repeat]. trivial.
            }
            rewrite Hhead; clear Hhead.
            cbn [array].
            replace (word.add (word.add Sstart' (word.mul (word.of_Z 8) i')) (word.of_Z 8)) with  (word.add Sstart' (word.mul (word.of_Z 8) (word.add i' (word.of_Z 1)))) by ring. ecancel_assumption.
        }

        {
          repeat straightline.
          (*then, the second loop does the multiplication properly*)
          refine ( tailrec (HList.polymorphic_list.cons _ (HList.polymorphic_list.cons _ (HList.polymorphic_list.cons _ (HList.polymorphic_list.cons _ (HList.polymorphic_list.cons _ (HList.polymorphic_list.cons _ (HList.polymorphic_list.cons _ (HList.polymorphic_list.cons _ HList.polymorphic_list.nil))))))))
               ("Astart":: "Bstart" :: "Sstart" :: "len" :: "i" :: nil)
               (fun l A aval B bval S Ra Rb R t m Astart Bstart Sstart len i => PrimitivePair.pair.mk
                                           (
                                            m =* array scalar (word.of_Z 8) Astart A *
                                              array scalar (word.of_Z 8) Bstart B *
                                              array scalar (word.of_Z 8) Sstart S * R /\
                                            word.unsigned len = Z.of_nat (List.length A)  /\
                                            word.unsigned len = Z.of_nat (List.length B)  /\
                                            word.unsigned len = Z.of_nat (List.length S) /\
                                            @eval r (Z.to_nat (word.unsigned len)) (List.map word.unsigned A) = aval /\
                                            @eval r (Z.to_nat (word.unsigned len)) (List.map word.unsigned B) = bval /\
                                            @eval r (Z.to_nat (word.unsigned len)) (List.map word.unsigned S) mod prime =
                                            @eval r (Z.to_nat (word.unsigned i)) (List.map word.unsigned A)
                                            * bval * ri^(word.unsigned i) mod prime /\
                                             0 <= word.unsigned i <= word.unsigned len /\
                                             l = Z.to_nat (word.unsigned len - word.unsigned i)
                                           )
                                    (fun t' m' Astart' Bstart' Sstart' len' i' =>
                                     (
                                     t = t' /\ Astart = Astart' /\ Bstart = Bstart' /\ Sstart = Sstart' /\ len = len' /\
                                     exists S',
                                       m' =* array scalar (word.of_Z 8) Astart A *
                                              array scalar (word.of_Z 8) Bstart B *
                                              array scalar (word.of_Z 8) Sstart S' * R /\
                                       @eval r (Z.to_nat (word.unsigned len)) (List.map word.unsigned S') mod prime =
                                       aval * bval * ri^(word.unsigned len) mod prime
                                     )
                                    )
               )
               lt _ _ _ _ _ _ _ _ _ _ _ _ _);
        cbn [reconstruct map.putmany_of_list HList.tuple.to_list
         HList.hlist.foralls HList.tuple.foralls
         HList.hlist.existss HList.tuple.existss
         HList.hlist.apply  HList.tuple.apply
         HList.hlist
         List.repeat Datatypes.length
         HList.polymorphic_list.repeat HList.polymorphic_list.length
         PrimitivePair.pair._1 PrimitivePair.pair._2] in *.

          { repeat straightline. }

          { exact Wf_nat.lt_wf. }

          { repeat straightline; subst_words.
            replace (word.add x1 (word.mul (word.of_Z 8) (word.of_Z 0))) with (x1) in H11 by ring.
            rewrite word.unsigned_of_Z_0 in H11. replace (word.unsigned x2 - 0) with (word.unsigned x2) in H11 by ring.
            repeat split.
            - ecancel_assumption.
            - assumption.
            - assumption.
            - cbv [zeros]. rewrite repeat_length. rewrite H3. rewrite Nat2Z.id. trivial.
            - rewrite word.unsigned_of_Z_0.

              assert (eval_zero: forall beep boop,  @eval r beep (map word.unsigned (zeros boop)) = 0 ).
              { clear; intros.
                cbv [zeros eval Core.Positional.eval Core.Associational.eval Core.Positional.to_associational].
                generalize dependent (map (UniformWeight.uweight r) (seq 0 beep)).
                induction (Z.to_nat boop).
                - simpl. destruct l; trivial.
                - intros l'. cbn [repeat map]. rewrite word.unsigned_of_Z_0. destruct l'; trivial.
                  cbn [combine map fst snd fold_right]. rewrite IHn. ring.
              }

              rewrite eval_zero.

              assert (eval_in_name_only: forall xs, @eval r 0 xs = 0).
              {  clear; intros.
                cbv [eval Core.Positional.eval Core.Associational.eval Core.Positional.to_associational].
                reflexivity.
              }
              rewrite eval_in_name_only. eexists.

            - rewrite word.unsigned_of_Z_0. reflexivity.


            - rewrite word.unsigned_of_Z_0. rewrite H3. apply Nat2Z.is_nonneg.

          }

          { repeat straightline.
            (* Same two compatibility steps as in the first loop above:
               the [lazymatch] is a no-op on Rocq >= 9.3 (rocq-prover/rocq#22182)
               and can be removed once Rocq < 9.3 support is dropped; the
               [match] inlining the [br := if word.ltu ...] local definition is
               a no-op on Rocq < 9.3. *)
            all: try lazymatch goal with
                 | |- Markers.unique (Markers.left _) =>
                   eexists; split; [ repeat straightline | repeat straightline; split ]
                 end.
            all: try match goal with
                 | br := (if word.ltu _ _ then _ else _) |- _ => unfold br in *; try clear br
                 end.

            (*loop exits properly*)
            2: {
              repeat straightline; repeat split; eauto. eexists. split.
              1: { ecancel_assumption. }
              destruct (word.ltu x16 x15) eqn: Hbreak.
              - rewrite word.unsigned_of_Z_1 in H15; inversion H15.
              - subst x5.  rewrite word.unsigned_ltu in Hbreak.
                assert (word.unsigned x15 = word.unsigned x16) by Lia.lia.
                rewrite H10 in *. assumption.

            }

            (*loop body good*)
            (* This was [repeat (repeat eexists; straightline)], which is not
               robust: [t1; t2] is discarded entirely when [t2] fails on any goal
               produced by [t1], and on Rocq >= 9.3 (rocq-prover/rocq#22182) this
               point is reached with [straightline] already at a fixpoint, so
               [straightline] fails on the [call ...] goal produced by
               [repeat eexists] and the whole loop was a no-op.  Decoupling the
               two keeps the [repeat eexists] progress on all versions. *)
            repeat eexists. all: repeat straightline.

            - eapply load_word_of_sep. seprewrite_in @array_address_inbounds H6.

              4: { ecancel_assumption. }

               { destruct (word.ltu x16 x15) eqn: Hbreak; try (rewrite word.unsigned_of_Z_0 in H15; contradiction);
              rewrite word.unsigned_ltu in Hbreak; assert (Hiupper : word.unsigned x16 < Z.of_nat (length x4)) by Lia.lia;
                clear H14 H15 Hbreak.
                 assert (Hilower: 0 <= word.unsigned x16) by apply word.unsigned_range.
                 ZnWords. }

               { clear. ZnWords. }


               {
                 replace (word.sub (word.add x12 (word.mul (word.of_Z 8) x16)) x12)
                   with (word.mul (word.of_Z 8) x16) by ring.
                 eexists. }

            - straightline_call.
              { repeat split.
                - ecancel_assumption.
                - assumption.
                - assumption.
              }
              repeat straightline.

              rename x4 into A'; rename x6 into B'; rename x8 into S'.
              rename x12 into Astart'; rename x13 into Bstart'; rename x14 into Sstart'.
              rename x5 into aval'; rename x7 into bval'; rename x15 into len; rename x16 into i'.
              rename x11 into R'. rename x17 into Snew.

              exists A'. exists aval'. exists B'. exists bval'. exists Snew.
              exists "duopus".
              exists "voltaire".
              eexists.
              exists (Z.to_nat (word.unsigned len - word.unsigned i)).
              split.
              { destruct (word.ltu i' len) eqn: Hbreak; try (rewrite word.unsigned_of_Z_0 in H15; contradiction);
                     rewrite word.unsigned_ltu in Hbreak; assert (Hiupper : word.unsigned i' < word.unsigned len) by Lia.lia;
                  subst i.
                split. {  ecancel_assumption. } repeat split; eauto.
                2: { clear - Hiupper. ZnWords. }
                {
                  rewrite <- H21.

                  assert ( no_overflow: (Z.of_nat (length Snew))*8 < 2^64).
                  2: {

                  rename H7 into HAlen; rename H8 into HBlen; rename H9 into HSoldlen;
                  rename H19 into HSnewlen; rename H13 into Holdeval.

                  assert (Hivalid: word.unsigned (word.add i' (word.of_Z 1)) = word.unsigned i' + 1) by
                    (clear - Hiupper; ZnWords).

                  rewrite Hivalid. assert (8*(word.unsigned i') < 2^64) by Lia.lia.

                  replace (@word.unsigned 64 word (@word.mul 64 word (@word.of_Z 64 word 8) i') /
                             @word.unsigned 64 word (@word.of_Z 64 word 8)) with (@word.unsigned 64 word i').

                  2:{
                    rewrite word.unsigned_mul.
                    rewrite word.unsigned_of_Z. cbv [word.wrap].
                    replace (8 mod 2^64) with 8 by reflexivity.
                    replace ((8 * word.unsigned i') mod 2 ^ 64) with (8 * word.unsigned i') by
                        (symmetry; apply Z.mod_small; Lia.lia).
                    rewrite Z.mul_comm.
                    symmetry; apply Z_div_mult. reflexivity.
                  }

                  rewrite H12.

                  instantiate (1 := (word.of_Z 0)).

                  rewrite Z2Nat.inj_add; try Lia.lia.

                  rewrite eval_one_further.

                  2: { rewrite map_length. rewrite Z2Nat.id; Lia.lia. }
                  2: { Lia.lia. }

                  rewrite Z.mul_mod_l. rewrite Z.add_mod_r. rewrite Holdeval.
                  rewrite <- Z.add_mod_r. rewrite <- Z.mul_mod_l.
                  rewrite Z2Nat.id; try Lia.lia.
                  rewrite Z.mul_add_distr_r.
                  repeat rewrite <- Z.mul_assoc.
                  replace (ri ^ word.unsigned i' * ri) with (ri * ri ^ word.unsigned i') by apply Z.mul_comm.
                  rewrite Pow.Z.pow_mul_base; try Lia.lia.
                  repeat rewrite Z.mul_assoc.
                  rewrite ListUtil.skipn_map. rewrite <- hd_map. rewrite word.unsigned_of_Z_0.

                  pose (Abig := hd 0 (map word.unsigned (skipn (Z.to_nat (word.unsigned i')) A')) ).
                  replace (hd 0 (map word.unsigned (skipn (Z.to_nat (word.unsigned i')) A'))) with Abig; try trivial.
                  pose (Arest := @eval r (Z.to_nat (@word.unsigned 64 word i')) (@map (@word.rep 64 word) Z (@word.unsigned 64 word) A')).
                  replace (@eval r (Z.to_nat (@word.unsigned 64 word i')) (@map (@word.rep 64 word) Z (@word.unsigned 64 word) A')) with Arest; try trivial.

                  rewrite Z.mul_add_distr_r. rewrite Z.mul_add_distr_r. rewrite Z.add_comm.

                  repeat rewrite <- Z.mul_assoc.
                  replace ((2^r) ^ word.unsigned i' * (Abig * (bval' * ri ^ (word.unsigned i' + 1)))) with ((Abig * (bval' * ri ^ (word.unsigned i' + 1)))*(2^r)^word.unsigned i') by apply Z.mul_comm.
                  repeat rewrite <- Z.mul_assoc.

                  replace ((ri ^ (word.unsigned i' + 1) * (2^r) ^ word.unsigned i')) with ( ri * (ri*(2^r)) ^ (word.unsigned i')).
                  2: {
                    rewrite <- Pow.Z.pow_mul_base; try rewrite Z.pow_mul_l; Lia.lia.
                  }

                  rewrite Z.add_mod_r. symmetry. rewrite Z.add_mod_r.

                  replace ((Abig * (bval' * (ri * (ri * (2^r)) ^ word.unsigned i'))) mod prime) with ((Abig * (bval' * ri)) mod prime).
                  1: { trivial. }

                    rewrite Z.mul_mod_r. symmetry. rewrite Z.mul_mod_r.

                  replace (((bval' * (ri * (ri * (2^r)) ^ word.unsigned i')) mod prime)) with ((bval' * ri) mod prime).
                  1: { trivial. }

                  rewrite Z.mul_mod_r. symmetry. rewrite Z.mul_mod_r.

                  replace ((ri * (ri * (2^r)) ^ word.unsigned i') mod prime) with (ri mod prime).
                  1: {trivial. }

                  rewrite Z.mul_mod_r. replace ((ri * (2^r)) ^ word.unsigned i' mod prime) with 1.
                  1: { rewrite Z.mul_1_r. reflexivity. }

                  rewrite Z.mod_pow_full. rewrite ri_correct. rewrite Z.pow_1_l; try Lia.lia. rewrite Zmod_1_l; try Lia.lia.

                  }
                  (* [Snew] alone does not bound its own length strictly (see the
                     NOTE on [array_small] near the top of this file); we use the
                     fact that the disjoint, equally long array [A'] also lives in
                     [a0], via [array_small_strict]. *)
                  assert (exists Rsnew, a0 =* array scalar (word.of_Z 8) Sstart' Snew *
                                                array scalar (word.of_Z 8) Astart' A' * Rsnew).
                  2: {
                    destruct H17 as [Rsnew H17].
                    apply array_small_strict with (start := Sstart') (start2 := Astart')
                        (arr2 := A') (m := a0) (R := Rsnew).
                    - apply H17.
                    - Lia.lia.
                  }
                  eexists. ecancel_assumption.
              }

              {
                clear -Hbreak.
                assert (word.unsigned i' < word.unsigned len) by Lia.lia.
                ZnWords.
              }

              }

              {
                 destruct (word.ltu i' len) eqn: Hbreak; try (rewrite word.unsigned_of_Z_0 in H15; contradiction);
                     rewrite word.unsigned_ltu in Hbreak; assert (Hiupper : word.unsigned i' < word.unsigned len) by Lia.lia;
                  subst i.
                repeat split.
                 - clear -Hiupper H14. ZnWords.
                 - repeat (destruct H17 as [maybewin H17]; try trivial; clear maybewin).
                 - repeat (destruct H17 as [maybewin H17]; try trivial; clear maybewin).
                 - repeat (destruct H17 as [maybewin H17]; try trivial; clear maybewin).
                 - repeat (destruct H17 as [maybewin H17]; try trivial; clear maybewin).
                 - repeat (destruct H17 as [maybewin H17]; try trivial; clear maybewin).
                 - destruct H17 as [_ H17]. destruct H17 as [_ H17]. destruct H17 as [_ H17].
                   destruct H17 as [_ H17]. destruct H17 as [_ H17]. destruct H17 as [Ssss H17].
                   destruct H17 as [Hmem Heval]. exists Ssss. split.
                   + ecancel_assumption.
                   + trivial.

              }
              }
              repeat straightline. repeat split; trivial. exists x9. split.
          - ecancel_assumption.
          - symmetry. subst aval. subst bval. trivial.
        }
        Unshelve.
        (* Positional bullets here would depend on the shelf order, which changes
           in Rocq 9.3 (rocq-prover/rocq#22182: a restricted shelved evar now
           keeps its position instead of moving to the end), so solve these
           order-independently. *)
        all: eauto.
   - exact String.HelloWorld.
   - exact " :) ".

    Qed.

End WithParameters.
