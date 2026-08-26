Require Import Bedrock.P256.Specs.

Import Specs.NotationsCustomEntry Specs.coord Specs.point.

Import bedrock2.Syntax bedrock2.NotationsCustomEntry
LittleEndianList
ZArith.BinInt
BinInt BinNat Init.Byte
PrimeFieldTheorems ModInv
micromega.Lia
coqutil.Byte
Lists.List micromega.Lia
Jacobian
Coq.Strings.String Coq.Lists.List
ProgramLogic WeakestPrecondition
ProgramLogic.Coercions
Word.Interface OfListWord Separation SeparationLogic
letexists
BasicC64Semantics
ListIndexNotations
SepAutoArray
symmetry
PeanoNat micromega.Lia
Tactics
UniquePose
micromega.Lia Word.Properties.

Import ListIndexNotations.
Local Open Scope list_index_scope.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.

Import (notations) coqutil.Map.Memory.
Import bedrock2.wsize.

Definition br_value_barrier := func! (a) ~> a {
  /*skip*/ (* insert appropriate incantation for compilers that optimize values *)
}.

Definition br_declassify := func! (a) ~> a {
  /*skip*/ (* insert appropriate incantation for ctgrind *)
}.

Definition br_broadcast_odd := func! (x) ~> y {
  unpack! x = br_value_barrier(x&$1);
  y = -x
}.

Definition br_broadcast_negative := func! (x) ~> y {
  y = x.>>$wmask;
  unpack! y = br_value_barrier(y)
}.

Definition br_broadcast_nonzero := func! (x) ~> y {
  unpack! y = br_broadcast_negative(x | -x)
}.

Lemma value_barrier_ok : program_logic_goal_for_function! br_value_barrier.
Proof. cbv [spec_of_value_barrier]; repeat straightline. Qed.

Lemma br_declassify_ok : program_logic_goal_for_function! br_declassify.
Proof. cbv [spec_of_br_declassify]; repeat straightline. Qed.

Lemma br_broadcast_odd_ok : program_logic_goal_for_function! br_broadcast_odd.
Proof.
  cbv [spec_of_br_broadcast_odd].
  repeat straightline.
  straightline_call; repeat straightline.
  subst x0 y.
  try rewrite word.sub_0_l.
  cbv [word.broadcast]; apply f_equal.
  apply word.unsigned_inj, Z.bits_inj'; intros i Hi.
  rewrite word.unsigned_and, !word.unsigned_of_Z, !word.testbit_wrap.
  f_equal. f_equal. change (word.wrap 1) with (Z.ones 1). rewrite Z.land_ones by lia.
  rewrite <-Z.bit0_mod, Z.bit0_odd; trivial.
Qed.

Lemma br_broadcast_negative_ok : program_logic_goal_for_function! br_broadcast_negative.
Proof.
  cbv [spec_of_br_broadcast_negative].
  repeat straightline.
  straightline_call; repeat straightline.
  subst y.
  rewrite word.signed_lts, <-word.testbit_msb.
  setoid_rewrite eval_wmask'.
  setoid_rewrite word.srs_msb; trivial.
Qed.

Lemma br_broadcast_nonzero_ok : program_logic_goal_for_function! br_broadcast_nonzero.
Proof.
  cbv [spec_of_br_broadcast_nonzero].
  repeat straightline.
  straightline_call; repeat straightline.
  apply f_equal, Bool.eq_true_iff_eq; rewrite Bool.negb_true_iff, Z.eqb_neq, <-word.nz_signed.
  try rewrite word.sub_0_l.
  rewrite word.signed_lts, word.signed_of_Z_nowrap by lia.
  rewrite <-word.testbit_msb, word.unsigned_or_nowrap, Z.lor_spec, !word.testbit_msb.
  case Z.ltb_spec; intros; cbn [orb]; try lia.
  setoid_rewrite word.signed_opp_nowrap; intuition ZnWords.ZnWords.
Qed.


Definition br_cmov := func! (c, vnz, vz) ~> r {
  unpack! m = br_broadcast_nonzero(c);
  r = m & vnz | ~m & vz
}.

Lemma br_cmov_ok : program_logic_goal_for_function! br_cmov.
Proof.
  cbv [spec_of_br_cmov].
  repeat (straightline || straightline_call).
  subst r x; cbn [Semantics.interp_op1] in *.
  pose proof word.unsigned_range vz.
  pose proof word.unsigned_range vnz.
  case Z.eqb_spec; intros; unfold word.broadcast in *; cbn [Z.b2z negb].
  all : apply word.unsigned_inj;
    repeat rewrite ?word.unsigned_or, word.unsigned_and, ?word.unsigned_opp, ?word.unsigned_not, ?word.unsigned_of_Z_0, ?word.unsigned_of_Z_1; cbv [word.wrap].
  all : apply Z.bits_inj'; intros i Hi;
    repeat rewrite <-?Z.land_ones, ?Z.land_spec, ?Z.lor_spec, ?Z.testbit_ones, ?Z.lnot_spec, ?Z.testbit_0_l by try ZnWords.ZnWords.
  all: repeat (((case Z.ltb_spec; [|]; intros)||(case Z.leb_spec; [|]; intros)); rewrite
      ?Bool.andb_true_l, ?Bool.andb_true_r, ?Bool.orb_true_l, ?Bool.orb_true_r,
      ?Bool.andb_false_l, ?Bool.andb_false_r, ?Bool.orb_false_l, ?Bool.orb_false_r,
      ?Z.testbit_0_l, ?prove_Zeq_bitwise.testbit_minus1, ?Z.testbit_neg_r, ?Z.testbit_high
    by intuition (idtac;
         match goal with
         | H : ?x < ?y^?a |- ?x < ?y^?b =>
             apply (Z.lt_le_trans _ (y^a)), Z.pow_le_mono_r; lia
         | _ => lia
         end);
    cbn [negb]; trivial; try lia).
Qed.

Definition br_abs := func! (k, sign_mask) ~> r {
  (* Alternatively we could have called br_cmov. *)
  r = (k ^ sign_mask) + (sign_mask & $1)
}.

#[local] Ltac div_mod_lia := rewrite ?word.signed_eq_swrap_unsigned, ?word.swrap_as_div_mod in *;
      PreOmega.Z.to_euclidean_division_equations; lia.

Lemma opp_sub_opp_add n m : - n - m = - (n + m). Proof. lia. Qed.

Lemma br_abs_ok : program_logic_goal_for_function! br_abs.
Proof.
  cbv [spec_of_br_abs]. repeat straightline.

  subst r.
  pose proof word.unsigned_range k.
  destruct (Z.abs_spec (word.signed k)) as [[? ->] | [? ->]].
    { repeat (rewrite ?H, ?word.unsigned_add_nowrap, ?unsigned_xor_nowrap,
      ?word.unsigned_and_nowrap, ?word.unsigned_of_Z_nowrap,
      ?word.unsigned_xor_nowrap, ?Z.land_0_l, ?Z.lxor_0_r;
      try (lia || ZnWords.ZnWords); try (case Z.ltb_spec; intros)).
      div_mod_lia. }
    { repeat rewrite ?H, ?word.unsigned_add_nowrap, ?unsigned_xor_nowrap,
      ?word.unsigned_and_nowrap, ?word.unsigned_of_Z_nowrap,
      ?word.unsigned_xor_nowrap, ?Hsign, ?Z.land_ones; try (lia || ZnWords.ZnWords);
      try (case Z.ltb_spec; intros); try div_mod_lia.
      all: rewrite Z.land_comm, Z.land_ones_low by (lia || cbv; trivial).
      all: rewrite Z.lxor_comm, <- word.unsigned_not_nowrap, word.unsigned_not;
        rewrite Zbitwise.Z.lnot_eq_pred_opp.
      all: unfold word.wrap;
        rewrite opp_sub_opp_add, Modulo.Z.mod_opp_small by ZnWords.ZnWords.
      all: div_mod_lia. }
Qed.

Definition br_memset := func! (p_d, v, n) {
  while n {
    store1(p_d, v);
    p_d = p_d+$1;
    n = n-$1
  }
}.

Definition br_memcxor := func! (p_d, p_s, n, m) {
  while n {
    store1(p_d, load1(p_d) | (m & load1(p_s)));
    p_d = p_d+$1;
    p_s = p_s+$1;
    n = n-$1
  }
}.


Local Lemma sep_of_list_word_at_cons (bb : Init.Byte.byte) (ll : list Init.Byte.byte) (aa : word.rep)
  (Hl : Z.of_nat (Datatypes.length ll) < 2^64) :
  Lift1Prop.iff1 (sepclause_of_map ((cons bb ll)$@aa))
                 (sep (ptsto aa bb) (sepclause_of_map (ll$@(word.add aa (word.of_Z 1))))).
Proof.
  rewrite <-(Array.array1_iff_eq_of_list_word_at aa (cons bb ll)) by (cbn [Datatypes.length]; lia).
  rewrite <-(Array.array1_iff_eq_of_list_word_at (word.add aa (word.of_Z 1)) ll) by lia.
  cbn [Array.array]. reflexivity.
Qed.

Lemma br_memset_ok : program_logic_goal_for_function! br_memset.
Proof.
  cbv [spec_of_br_memset]; repeat straightline.
  refine ((Loops.tailrec
    (HList.polymorphic_list.cons _ (HList.polymorphic_list.cons _ HList.polymorphic_list.nil))
    ((cons "p_d" (cons "v" (cons "n" nil))) : list String.string))
    (fun k (d : list Byte.byte) (R : Interface.map.rep -> Prop) t m p_d v n =>
       PrimitivePair.pair.mk
       (k = word.unsigned n /\ Z.of_nat (length d) = word.unsigned n /\ (d$@p_d * R)%sep m)
       (fun T M P_D V N =>
          T = t /\ ((repeat (Byte.byte.of_Z (word.unsigned v)) (Z.to_nat (word.unsigned n)))$@p_d * R)%sep M))
    (fun x y => 0 <= x < y)
    _ _ _ _ _ _ _);
  Loops.loop_simpl.
  all: try exact (Z.lt_wf 0).
  all: try (repeat straightline).
  1: exact (conj H0 H).
  3: ecancel_assumption.
  2: { destruct x; cbn [Datatypes.length] in H2; [|exfalso; lia].
       rewrite H1; cbn [Z.to_nat repeat]; exact H3. }
  destruct x as [|b x]; cbn [Datatypes.length] in H2; [exfalso; lia|].
  pose proof word.unsigned_range x3.
  seprewrite_in_by sep_of_list_word_at_cons H3 ltac:(lia).
  repeat straightline.
  eexists x, _, (word.unsigned n).
  repeat straightline.
  1: { split; [ZnWords.ZnWords | ecancel_assumption]. }
  split; [ZnWords.ZnWords|].
  intros T M ? ? ? [HT HM]; split; [exact HT|].
  replace (Z.to_nat (word.unsigned x3)) with (S (Z.to_nat (word.unsigned n)))
    by (subst n; ZnWords.ZnWords).
  cbn [repeat].
  use_sep_assumption.
  rewrite sep_of_list_word_at_cons.
  1: cancel.
  rewrite repeat_length; ZnWords.ZnWords.
Qed.

(* NOTE: [br_memcxor] was corrected to match [spec_of_br_memcxor]: the loop
   body now advances [p_s] alongside [p_d] (previously every iteration re-read
   s[0]), and it combines the bytes with [|] ([bopname.or], i.e. [Z.lor])
   rather than [^], matching [Specs.Byte.xor], which is defined as
   [byte.of_Z (Z.lor a b)].  With those two fixes the spec holds. *)
Lemma br_memcxor_ok : program_logic_goal_for_function! br_memcxor.
Proof.
  cbv [spec_of_br_memcxor]; repeat straightline.
  refine ((Loops.tailrec
    (HList.polymorphic_list.cons _ (HList.polymorphic_list.cons _
     (HList.polymorphic_list.cons _ HList.polymorphic_list.nil)))
    ((cons "p_d" (cons "p_s" (cons "n" (cons "m" nil)))) : list String.string))
    (fun k (d : list Byte.byte) (s : list Byte.byte) (R : Interface.map.rep -> Prop)
         t m p_d p_s n msk =>
       PrimitivePair.pair.mk
       (k = word.unsigned n /\
        Z.of_nat (length d) = word.unsigned n /\
        Z.of_nat (length s) = word.unsigned n /\
        (d$@p_d * (s$@p_s * R))%sep m)
       (fun T M P_D P_S N MSK =>
          T = t /\ exists out,
          Z.of_nat (length out) = word.unsigned n /\
          (out$@p_d * (s$@p_s * R))%sep M /\
          (msk = word.of_Z 0 -> out = d) /\
          (msk = word.of_Z (-1) -> out = map (uncurry Byte.xor) (combine d s))))
    (fun x y => 0 <= x < y)
    _ _ _ _ _ _ _ _);
  Loops.loop_simpl.
  all: try exact (Z.lt_wf 0).
  all: try (repeat straightline).
  1: exact (conj H0 (conj H1 H)).
  3: { exists x3; repeat apply conj; [exact H3 | ecancel_assumption | exact H5 | exact H6]. }
  2: { destruct x; cbn [Datatypes.length] in H3; [|exfalso; lia].
       destruct x0; cbn [Datatypes.length] in H4; [|exfalso; lia].
       exists nil; cbn [map combine]; repeat apply conj;
         [ rewrite H2; reflexivity | exact H5 | reflexivity | reflexivity ]. }
  destruct x as [|b x]; cbn [Datatypes.length] in H3; [exfalso; lia|].
  destruct x0 as [|cc x0]; cbn [Datatypes.length] in H4; [exfalso; lia|].
  pose proof word.unsigned_range x4.
  seprewrite_in_by (sep_of_list_word_at_cons b x x2) H5 ltac:(lia).
  seprewrite_in_by (sep_of_list_word_at_cons cc x0 x3) H5 ltac:(lia).
  repeat straightline.
  eexists x, x0, _, (word.unsigned n).
  repeat straightline.
  1: { repeat apply conj; [ZnWords.ZnWords | ZnWords.ZnWords | ecancel_assumption]. }
  split; [ZnWords.ZnWords|].
  intros T M ? ? ? ? [HT [out [Hlen [Hsep [Hz Hmone]]]]]; split; [exact HT|].
  exists (Byte.byte.of_Z (word.unsigned v0) :: out).
  repeat apply conj.
  1: { cbn [Datatypes.length]; ZnWords.ZnWords. }
  1: { use_sep_assumption.
       rewrite (sep_of_list_word_at_cons (Byte.byte.of_Z (word.unsigned v0)) out x2) by ZnWords.ZnWords.
       rewrite (sep_of_list_word_at_cons cc x0 x3) by ZnWords.ZnWords.
       cancel. }
  1: { intros Hx5; rewrite (Hz Hx5); f_equal; subst v0; rewrite Hx5.
       pose proof byte.unsigned_range b; pose proof byte.unsigned_range cc.
       apply byte.unsigned_inj.
       rewrite byte.unsigned_of_Z; cbv [byte.wrap].
       rewrite word.unsigned_or, word.unsigned_and, !word.unsigned_of_Z_nowrap by lia.
       rewrite Z.land_0_l.
       cbv [word.wrap]. rewrite (Z.mod_small 0) by lia. rewrite Z.lor_0_r.
       rewrite (Z.mod_small (byte.unsigned b)) by lia.
       rewrite Z.mod_small by lia. reflexivity. }
  intros Hx5; cbn [combine map uncurry].
  rewrite (Hmone Hx5); f_equal; subst v0; rewrite Hx5.
  cbv [Byte.xor].
  pose proof byte.unsigned_range b; pose proof byte.unsigned_range cc.
  apply byte.unsigned_inj.
  rewrite !byte.unsigned_of_Z; cbv [byte.wrap].
  rewrite word.unsigned_or; cbv [word.wrap].
  rewrite Zdiv.Z.mod_mod_divide by (exists (2^56); reflexivity).
  rewrite (word.unsigned_of_Z_nowrap (byte.unsigned b)) by lia.
  rewrite word.unsigned_and; cbv [word.wrap].
  rewrite (word.unsigned_of_Z_nowrap (byte.unsigned cc)) by lia.
  rewrite word.unsigned_of_Z; cbv [word.wrap].
  change ((-1) mod 2^64) with (Z.ones 64).
  rewrite Z.land_comm, Z.land_ones by lia.
  rewrite (Z.mod_small (byte.unsigned cc)) by lia.
  rewrite (Z.mod_small (byte.unsigned cc)) by lia.
  reflexivity.
Qed.
