From Coq Require Import ZArith Znumtheory.
Require Import Crypto.Algebra.Field.
From Crypto Require Import PrimeFieldTheorems ModInv.
Require Import Crypto.Spec.WeierstrassCurve.
Require Import Crypto.Curves.Weierstrass.Affine.
Require Import Crypto.Curves.Weierstrass.AffineProofs.

Local Open Scope positive_scope.

Definition p256 := 2^256 - 2^224 + 2^192 + 2^96 - 1.

From Coq Require Import List. Import ListNotations.
From Coqprime Require Import PocklingtonCertificat(Pocklington_refl,singleCertif(..)).

#[export] Instance prime_p256 : prime p256.
Proof.
  remember prime; vm_compute; subst.
  simple refine (Pocklington_refl
    (Pock_certif _ 6 [(6700417,1);(490463,1);(65537,1);(641,1);(257,1);(17,1);(5,2);(3,1);(2,1)] 0x6f199ff1e192ee086c186e)
    [ Pock_certif 6700417 5 [(3,1);(2,7)] 552;
      Pock_certif 490463 7 [(53,1);(2,1)] 174;
      Pock_certif 65537 3 [(2,16)] 1;
      Pock_certif 641 3 [(2,7)] 1;
      Pock_certif 257 3 [(2,8)] 1;
      Pock_certif 53 2 [(2,2)] 4;
      Pock_certif 17 3 [(2,4)] 1;
      Pock_certif 5 2 [(2,2)] 1;
      Proof_certif 3 prime_3;
      Proof_certif 2 prime_2] _)%positive.
  native_cast_no_check (@eq_refl bool true).
Qed.

Add Field Private_field : (Algebra.Field.field_theory_for_stdlib_tactic (T:=F p256)).

#[local] Definition a : F p256 := F.opp (1+1+1).
#[local] Definition b : F p256 := F.of_Z _ 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b.

#[export] Instance p256_char_ge_3 : @Ring.char_ge (F p256) eq F.zero F.one F.opp F.add F.sub F.mul 3.
Proof. intros n Hn. apply (@F.char_gt p256). cbv [p256]. Lia.lia. Qed.
#[export] Instance p256_char_ge_12 : @Ring.char_ge (F p256) eq F.zero F.one F.opp F.add F.sub F.mul 12.
Proof. intros n Hn. apply (@F.char_gt p256). cbv [p256]. Lia.lia. Qed.

#[local] Notation Wpoint := (@W.point (F p256) eq F.add F.mul a b).

#[refine, export] Instance curve_commutative_group : Hierarchy.commutative_group (T:=Wpoint) :=
  (W.commutative_group p256_char_ge_3 (a:=a)(b:=b)).
Proof. cbv [id]. Decidable.vm_decide. Defined.

(* Intentionally overloading W.mul from WeierstrassCurve.v here, cause they are the same thing. *)
Module W.
  Definition mul := ScalarMult.scalarmult_ref
    (G := Wpoint)
    (add := W.add)
    (zero := W.zero)
    (opp := W.opp).
End W.

Definition p256_group_order := 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551.

#[export] Instance prime_order : prime p256_group_order.
Proof.
  simple refine (Pocklington_refl
    (Pock_certif _ 7 [(187019741,1);(38189,1);(17449,1);(3407,1);(131,1);(71,1);(2,4)] 0xf72444b78fa654e632d4b)
    [ Pock_certif 187019741 2 [(9350987,1);(2,2)] 1;
      Pock_certif 9350987 2 [(229,1);(2,1)] 264;
      Pock_certif 38189 2 [(9547,1);(2,2)] 1;
      Pock_certif 17449 14 [(3,1);(2,3)] 1;
      Pock_certif 9547 2 [(37,1);(2,1)] 1;
      Pock_certif 3407 5 [(13,1);(2,1)] 26;
      Pock_certif 229 6 [(3,1);(2,2)] 1;
      Pock_certif 131 2 [(5,1);(2,1)] 1;
      Pock_certif 71 7 [(5,1);(2,1)] 1;
      Pock_certif 37 2 [(2,2)] 1;
      Pock_certif 13 2 [(2,2)] 1;
      Pock_certif 5 2 [(2,2)] 1;
      Proof_certif 3 prime_3;
      Proof_certif 2 prime_2] _)%positive.
  native_cast_no_check (@eq_refl bool true).
Qed.

(** ** Proof that the group order of P-256 is [p256_group_order] *)

From Coq Require Import Lia List Permutation Eqdep_dec.
Require Import Crypto.Algebra.Hierarchy Crypto.Algebra.Group Crypto.Algebra.ScalarMult.
Require Import Crypto.Util.Decidable.
Require Import Crypto.Arithmetic.ModularArithmeticTheorems.

Module P256Order.

Import ListNotations.
Local Open Scope Z_scope.

(* ---------- points are determined by their coordinates ---------- *)

Lemma W_point_eq (P Q : Wpoint) : W.coordinates P = W.coordinates Q -> P = Q.
Proof.
  destruct P as [cP HP], Q as [cQ HQ]; cbv [W.coordinates]; intro Hc; subst cQ.
  f_equal. destruct cP as [[x y]|[]].
  { apply (UIP_dec F.eq_dec). }
  { destruct HP, HQ; reflexivity. }
Qed.

Lemma W_eq_iff (P Q : Wpoint) : W.eq P Q <-> P = Q.
Proof.
  split.
  { destruct P as [[[x1 y1]|[]] HP], Q as [[[x2 y2]|[]] HQ];
      cbv [W.eq W.coordinates]; try solve [ intros [] | intros H; destruct H ];
      intros; apply W_point_eq; cbv [W.coordinates]; try reflexivity.
    intuition congruence. }
  { intros; subst Q; destruct P as [[[x1 y1]|[]] HP]; cbv [W.eq W.coordinates]; auto. }
Qed.

Global Instance Wpoint_eq_dec : DecidableRel (@eq Wpoint).
Proof.
  intros P Q. destruct (dec (W.eq P Q)) as [H|H]; [left|right]; rewrite <-W_eq_iff; assumption.
Defined.

(* ---------- the group laws, at Leibniz equality ---------- *)

Lemma Wadd_assoc (P Q R : Wpoint) : W.add P (W.add Q R) = W.add (W.add P Q) R.
Proof. apply W_eq_iff, associative. Qed.
Lemma Wadd_comm (P Q : Wpoint) : W.add P Q = W.add Q P.
Proof. apply W_eq_iff, commutative. Qed.
Lemma Wadd_0_l (P : Wpoint) : W.add W.zero P = P.
Proof. apply W_eq_iff, left_identity. Qed.
Lemma Wadd_0_r (P : Wpoint) : W.add P W.zero = P.
Proof. apply W_eq_iff, right_identity. Qed.
Lemma Wadd_opp_r (P : Wpoint) : W.add P (W.opp P) = W.zero.
Proof. apply W_eq_iff, right_inverse. Qed.
Lemma Wadd_opp_l (P : Wpoint) : W.add (W.opp P) P = W.zero.
Proof. apply W_eq_iff, left_inverse. Qed.
Lemma Wadd_cancel_l (P Q R : Wpoint) : W.add P Q = W.add P R -> Q = R.
Proof. rewrite <-!W_eq_iff. apply Group.cancel_left. Qed.

#[local] Instance Wmul_is_scalarmult :
  @ScalarMult.is_scalarmult Wpoint W.eq W.add W.zero W.opp W.mul
  := ScalarMult.scalarmult_ref_is_scalarmult.

Lemma Wmul_0_l (P : Wpoint) : W.mul 0 P = W.zero.
Proof. apply W_eq_iff, ScalarMult.scalarmult_0_l. Qed.
Lemma Wmul_1_l (P : Wpoint) : W.mul 1 P = P.
Proof. apply W_eq_iff, ScalarMult.scalarmult_1_l. Qed.
Lemma Wmul_succ_l (k : Z) (P : Wpoint) : W.mul (Z.succ k) P = W.add P (W.mul k P).
Proof. apply W_eq_iff, ScalarMult.scalarmult_succ_l. Qed.
Lemma Wmul_add_l (k l : Z) (P : Wpoint) : W.mul (k + l) P = W.add (W.mul k P) (W.mul l P).
Proof. apply W_eq_iff, ScalarMult.scalarmult_add_l. Qed.
Lemma Wmul_sub_l (k l : Z) (P : Wpoint) : W.mul (k - l) P = W.add (W.mul k P) (W.opp (W.mul l P)).
Proof. apply W_eq_iff, ScalarMult.scalarmult_sub_l. Qed.
Lemma Wmul_assoc (k l : Z) (P : Wpoint) : W.mul k (W.mul l P) = W.mul (l * k) P.
Proof. apply W_eq_iff, ScalarMult.scalarmult_assoc. Qed.
Lemma Wmul_zero_r (k : Z) : W.mul k W.zero = W.zero.
Proof. apply W_eq_iff, ScalarMult.scalarmult_zero_r. Qed.

(* ---------- an enumeration of the field ---------- *)

Lemma NoDup_map_inj {A B} (f : A -> B) (l : list A) :
  (forall x y, In x l -> In y l -> f x = f y -> x = y) -> NoDup l -> NoDup (map f l).
Proof.
  intros Hinj Hnd; revert Hinj; induction Hnd as [|x l Hx Hnd IH]; cbn [map]; intros Hinj.
  { constructor. }
  constructor.
  { intro Hin; apply in_map_iff in Hin; destruct Hin as (y & Hfy & Hiny).
    assert (x = y) as -> by (apply Hinj; cbn; auto). exact (Hx Hiny). }
  { apply IH; intros; apply Hinj; cbn; auto. }
Qed.

Definition Zenum : list Z := map Z.of_nat (seq 0 (Z.to_nat (Z.pos p256))).
Definition Fenum0 : list (F p256) := map (F.of_Z p256) Zenum.

Lemma p256_pos : 0 < Z.pos p256.
Proof. lia. Qed.

Lemma Zenum_range z : In z Zenum -> 0 <= z < Z.pos p256.
Proof.
  cbv [Zenum]; rewrite in_map_iff; intros (i & <- & Hi).
  apply in_seq in Hi. pose proof p256_pos. lia.
Qed.

Lemma Zenum_In z : 0 <= z < Z.pos p256 -> In z Zenum.
Proof.
  intros. cbv [Zenum]. apply in_map_iff. exists (Z.to_nat z).
  split; [lia|]. apply in_seq. lia.
Qed.

Lemma Fenum0_In (x : F p256) : In x Fenum0.
Proof.
  cbv [Fenum0]. apply in_map_iff. exists (F.to_Z x).
  split; [apply F.of_Z_to_Z|]. apply Zenum_In, F.to_Z_range, p256_pos.
Qed.

Lemma Fenum0_NoDup : NoDup Fenum0.
Proof.
  cbv [Fenum0]. apply NoDup_map_inj.
  { intros u v Hu Hv H. apply Zenum_range in Hu. apply Zenum_range in Hv.
    apply F.eq_of_Z_iff in H. rewrite !Z.mod_small in H by lia. exact H. }
  { cbv [Zenum]. apply NoDup_map_inj; [ intros; lia | apply seq_NoDup ]. }
Qed.

Lemma Fenum0_length : length Fenum0 = Z.to_nat (Z.pos p256).
Proof. cbv [Fenum0 Zenum]; rewrite !length_map, length_seq; reflexivity. Qed.

(* Package the enumeration opaquely: this prevents the kernel from ever trying to
   unfold a list with 2^256 elements during conversion. *)
Lemma Fenum_sig : { l : list (F p256) |
                    NoDup l /\ (forall x, In x l) /\ length l = Z.to_nat (Z.pos p256) }.
Proof.
  exists Fenum0. split; [apply Fenum0_NoDup|]. split; [apply Fenum0_In|apply Fenum0_length].
Qed.

Definition Fenum : list (F p256) := proj1_sig Fenum_sig.

Lemma Fenum_NoDup : NoDup Fenum.
Proof. exact (proj1 (proj2_sig Fenum_sig)). Qed.
Lemma Fenum_In (x : F p256) : In x Fenum.
Proof. exact (proj1 (proj2 (proj2_sig Fenum_sig)) x). Qed.
Lemma Fenum_length : length Fenum = Z.to_nat (Z.pos p256).
Proof. exact (proj2 (proj2 (proj2_sig Fenum_sig))). Qed.

(* ---------- an enumeration of the points ---------- *)

Definition oncurveb (x y : F p256) : bool :=
  if dec ((y*y = x*(x*x) + a*x + b)%F) then true else false.

Definition mkpt (x y : F p256) : list Wpoint :=
  match dec ((y*y = x*(x*x) + a*x + b)%F) with
  | left pf => cons (exist _ (inl (x, y)) pf) nil
  | right _ => nil
  end.

Definition Wtail : list Wpoint := flat_map (fun x => flat_map (mkpt x) Fenum) Fenum.

Definition Wenum : list Wpoint := cons W.zero Wtail.

Lemma len_cons {A} (x : A) (l : list A) : length (cons x l) = S (length l).
Proof. reflexivity. Qed.

Lemma Wenum_In (P : Wpoint) : In P Wenum.
Proof.
  cbv [Wenum Wtail]. destruct P as [[[x y]|[]] pf].
  2: { replace (exist _ (inr tt) pf : Wpoint) with (W.zero : Wpoint)
         by (apply W_point_eq; reflexivity).
       apply in_eq. }
  apply in_cons.
  apply (proj2 (in_flat_map _ _ _)). exists x; split; [apply Fenum_In|].
  apply (proj2 (in_flat_map _ _ _)). exists y; split; [apply Fenum_In|].
  cbv [mkpt]. destruct (dec ((y*y = x*(x*x) + a*x + b)%F)) as [pf'|npf].
  2: { exfalso; apply npf; exact pf. }
  replace (exist _ (inl (x,y)) pf : Wpoint) with (exist _ (inl (x,y)) pf' : Wpoint)
    by (apply W_point_eq; reflexivity).
  apply in_eq.
Qed.

Lemma length_le_2 {A} (l : list A) :
  NoDup l ->
  (forall u v w, In u l -> In v l -> In w l -> u = v \/ u = w \/ v = w) ->
  (length l <= 2)%nat.
Proof.
  intros Hnd H3. destruct l as [|u [|v [|w tl]]]; cbn [length]; try lia. exfalso.
  inversion Hnd as [|? ? Hu Hnd1]; subst. inversion Hnd1 as [|? ? Hv Hnd2]; subst.
  assert (In u (u::v::w::tl)) as Iu by (cbn; auto).
  assert (In v (u::v::w::tl)) as Iv by (cbn; auto).
  assert (In w (u::v::w::tl)) as Iw by (cbn; auto).
  destruct (H3 u v w Iu Iv Iw) as [E|[E|E]]; subst.
  { apply Hu; cbn; auto. }
  { apply Hu; cbn; auto. }
  { apply Hv; cbn; auto. }
Qed.

Lemma mkpt_length (x y : F p256) : length (mkpt x y) = (if oncurveb x y then 1 else 0)%nat.
Proof. cbv [mkpt oncurveb]; destruct (dec _); reflexivity. Qed.

Lemma length_flat_map_mkpt (x : F p256) (l : list (F p256)) :
  length (flat_map (mkpt x) l) = length (filter (oncurveb x) l).
Proof.
  induction l as [|y l IH]; [reflexivity|].
  cbn [flat_map filter]. rewrite length_app, IH, mkpt_length.
  destruct (oncurveb x y); cbn [length]; lia.
Qed.

Lemma roots_le_2 (x : F p256) : (length (filter (oncurveb x) Fenum) <= 2)%nat.
Proof.
  apply length_le_2; [ apply NoDup_filter, Fenum_NoDup | ].
  intros u v w Hu Hv Hw.
  apply filter_In in Hu; apply filter_In in Hv; apply filter_In in Hw.
  destruct Hu as [_ Hu], Hv as [_ Hv], Hw as [_ Hw]; revert Hu Hv Hw; cbv [oncurveb];
    destruct (dec ((u*u = x*(x*x) + a*x + b)%F)) as [Hu|_];
    destruct (dec ((v*v = x*(x*x) + a*x + b)%F)) as [Hv|_];
    destruct (dec ((w*w = x*(x*x) + a*x + b)%F)) as [Hw|_];
    intros; try discriminate.
  destruct (Field.only_two_square_roots_choice u v _ Hu Hv) as [E1|E1]; [auto|].
  destruct (Field.only_two_square_roots_choice u w _ Hu Hw) as [E2|E2]; [auto|].
  destruct (Field.only_two_square_roots_choice v w _ Hv Hw) as [E3|E3]; [auto|].
  right; left; rewrite E1, E3, Group.inv_inv; reflexivity.
Qed.

Lemma flat_map_length_bound {A B} (g : A -> list B) (k : nat) (l : list A) :
  (forall x, (length (g x) <= k)%nat) -> (length (flat_map g l) <= k * length l)%nat.
Proof.
  intros H; induction l as [|x l IH]; cbn [flat_map length]; [lia|].
  rewrite length_app, Nat.mul_succ_r. specialize (H x). lia.
Qed.

Lemma Wtail_length : (length Wtail <= 2 * Z.to_nat (Z.pos p256))%nat.
Proof.
  unfold Wtail.
  assert (Hb : forall x, (length (flat_map (mkpt x) Fenum) <= 2)%nat)
    by (intros x; rewrite length_flat_map_mkpt; apply roots_le_2).
  pose proof (flat_map_length_bound (fun x => flat_map (mkpt x) Fenum) 2 Fenum Hb) as H.
  rewrite Fenum_length in H. exact H.
Qed.

Lemma Wenum_length : (length Wenum <= 1 + 2 * Z.to_nat (Z.pos p256))%nat.
Proof. unfold Wenum. rewrite len_cons. pose proof Wtail_length. lia. Qed.


(* ---------- the deduplicated enumeration ---------- *)

Definition Wall : list Wpoint := nodup Wpoint_eq_dec Wenum.

Lemma Wall_NoDup : NoDup Wall.
Proof. unfold Wall. apply NoDup_nodup. Qed.

Lemma Wall_In (P : Wpoint) : In P Wall.
Proof. unfold Wall. apply (proj2 (nodup_In Wpoint_eq_dec Wenum P)). apply Wenum_In. Qed.

Lemma Wall_incl_Wenum : incl Wall Wenum.
Proof. unfold Wall; intros x Hx; exact (proj1 (nodup_In Wpoint_eq_dec Wenum x) Hx). Qed.

Lemma Wall_length : Z.of_nat (length Wall) <= 2 * Z.pos p256 + 1.
Proof.
  pose proof Wenum_length as H1.
  pose proof (NoDup_incl_length Wall_NoDup Wall_incl_Wenum) as H2.
  pose proof (Z2Nat.id (Z.pos p256) ltac:(lia)) as H3.
  lia.
Qed.


(* ---------- the sum of all group elements ---------- *)

Definition Wsum (l : list Wpoint) : Wpoint := fold_right W.add W.zero l.

Lemma Wadd_AC (P Q R : Wpoint) : W.add P (W.add Q R) = W.add Q (W.add P R).
Proof. rewrite Wadd_assoc, (Wadd_comm P Q), <-Wadd_assoc; reflexivity. Qed.

Lemma Wsum_perm (l l' : list Wpoint) : Permutation l l' -> Wsum l = Wsum l'.
Proof.
  intros H; induction H; cbv [Wsum] in *; cbn [fold_right] in *.
  { reflexivity. }
  { rewrite IHPermutation; reflexivity. }
  { rewrite Wadd_AC; reflexivity. }
  { etransitivity; eassumption. }
Qed.

Lemma Wsum_map_add (P : Wpoint) (l : list Wpoint) :
  Wsum (map (W.add P) l) = W.add (W.mul (Z.of_nat (length l)) P) (Wsum l).
Proof.
  induction l as [|Q l IH]; cbv [Wsum] in *; cbn [map fold_right length].
  { change (Z.of_nat 0) with 0; rewrite Wmul_0_l, Wadd_0_l; reflexivity. }
  rewrite IH, Nat2Z.inj_succ, Wmul_succ_l.
  rewrite <-!Wadd_assoc, (Wadd_AC Q). reflexivity.
Qed.

Lemma Wsum_shift (P : Wpoint) : Wsum (map (W.add P) Wall) = Wsum Wall.
Proof.
  apply Wsum_perm, NoDup_Permutation.
  { apply NoDup_map_inj; [ intros x y _ _ H; exact (Wadd_cancel_l P x y H) | apply Wall_NoDup ]. }
  { apply Wall_NoDup. }
  intros Q; split; intros _; [ apply Wall_In | ].
  apply (proj2 (in_map_iff (W.add P) Wall Q)).
  exists (W.add (W.opp P) Q); split; [| apply Wall_In].
  rewrite Wadd_assoc, Wadd_opp_r, Wadd_0_l; reflexivity.
Qed.

Lemma Wmul_card_zero (P : Wpoint) : W.mul (Z.of_nat (length Wall)) P = W.zero.
Proof.
  pose proof (Wsum_shift P) as H. rewrite Wsum_map_add in H.
  transitivity (W.add (W.add (W.mul (Z.of_nat (length Wall)) P) (Wsum Wall)) (W.opp (Wsum Wall))).
  { rewrite <-Wadd_assoc, Wadd_opp_r, Wadd_0_r; reflexivity. }
  { rewrite H, Wadd_opp_r; reflexivity. }
Qed.


(* ---------- the standard base point has order p256_group_order ---------- *)

Definition Gx : F p256 :=
  F.of_Z p256 0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296.
Definition Gy : F p256 :=
  F.of_Z p256 0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5.

Lemma G_oncurve : (Gy*Gy = Gx*(Gx*Gx) + a*Gx + b)%F.
Proof. Decidable.vm_decide. Qed.

Definition Gpt : Wpoint := exist _ (inl (Gx, Gy)) G_oncurve.

Fixpoint Wmul_pos (n : positive) (P : Wpoint) : Wpoint :=
  match n with
  | xH => P
  | xO m => let Q := Wmul_pos m P in W.add Q Q
  | xI m => let Q := Wmul_pos m P in W.add P (W.add Q Q)
  end.

Lemma Wmul_pos_correct (n : positive) (P : Wpoint) : Wmul_pos n P = W.mul (Z.pos n) P.
Proof.
  induction n as [n IH|n IH|]; cbn [Wmul_pos].
  { rewrite IH. replace (Z.pos n~1) with (1 + (Z.pos n + Z.pos n)) by lia.
    rewrite !Wmul_add_l, Wmul_1_l; reflexivity. }
  { rewrite IH. replace (Z.pos n~0) with (Z.pos n + Z.pos n) by lia.
    rewrite Wmul_add_l; reflexivity. }
  { symmetry; apply Wmul_1_l. }
Qed.

(* A modular inverse that is fast to evaluate: a binary extended gcd whose result
   is *checked* against the specification, so no correctness proof is needed. *)

Definition halve (m x : Z) : Z := if Z.even x then Z.div2 x else Z.div2 (x + m).

Fixpoint binv (fuel : nat) (m u v x1 x2 : Z) : Z :=
  match fuel with
  | O => x1
  | S f =>
      if Z.eqb u 1 then x1
      else if Z.eqb v 1 then x2
      else if Z.even u then binv f m (Z.div2 u) v (halve m x1) x2
      else if Z.even v then binv f m u (Z.div2 v) x1 (halve m x2)
      else if Z.leb v u then binv f m (u - v) v (x1 - x2) x2
      else binv f m u (v - u) x1 (x2 - x1)
  end.

Definition Finv_fast (x : F p256) : F p256 :=
  let t := F.of_Z p256 (binv 3000 (Z.pos p256) (F.to_Z x) (Z.pos p256) 1 0) in
  if dec ((t * x)%F = F.one) then t else F.inv x.

Lemma Finv_fast_correct (x : F p256) : F.inv x = Finv_fast x.
Proof.
  cbv [Finv_fast]; destruct (dec _) as [H|_]; [|reflexivity].
  symmetry; apply Field.left_inv_unique; exact H.
Qed.

Definition rdiv (u v : F p256) : F p256 := F.mul u (Finv_fast v).

Lemma rdiv_correct (u v : F p256) : F.div u v = rdiv u v.
Proof. cbv [F.div rdiv]; rewrite Finv_fast_correct; reflexivity. Qed.

Definition radd (c1 c2 : F p256 * F p256 + unit) : F p256 * F p256 + unit :=
  match c1, c2 with
  | inl (x1, y1), inl (x2, y2) =>
      if dec (x1 = x2)
      then if dec (y2 = F.opp y1)
           then inr tt
           else let k := rdiv ((F.one+(F.one+F.one))*(x1*x1)+a)%F ((F.one+F.one)*y1)%F in
                let x3 := (k*k-x1-x2)%F in
                let y3 := (k*(x1-x3)-y1)%F in
                inl (x3, y3)
      else let k := rdiv (y2-y1)%F (x2-x1)%F in
           let x3 := (k*k-x1-x2)%F in
           let y3 := (k*(x1-x3)-y1)%F in
           inl (x3, y3)
  | inr tt, inr tt => inr tt
  | inr tt, inl _ => c2
  | inl _, inr tt => c1
  end.

Lemma coord_add (P Q : Wpoint) :
  W.coordinates (W.add P Q) = radd (W.coordinates P) (W.coordinates Q).
Proof.
  destruct P as [[[x1 y1]|[]] pf1], Q as [[[x2 y2]|[]] pf2];
    cbv [W.add W.coordinates radd proj1_sig];
    repeat match goal with |- context[@Decidable.dec ?P ?d] => destruct (@Decidable.dec P d) end;
    rewrite ?rdiv_correct; try reflexivity; try contradiction.
Qed.

Fixpoint rmul_pos (n : positive) (c : F p256 * F p256 + unit) : F p256 * F p256 + unit :=
  match n with
  | xH => c
  | xO m => let t := rmul_pos m c in radd t t
  | xI m => let t := rmul_pos m c in radd c (radd t t)
  end.

Lemma coord_mul_pos (n : positive) (P : Wpoint) :
  W.coordinates (Wmul_pos n P) = rmul_pos n (W.coordinates P).
Proof.
  induction n as [n IH|n IH|]; cbn [Wmul_pos rmul_pos];
    rewrite ?coord_add, ?IH; reflexivity.
Qed.

Lemma order_G_raw : rmul_pos p256_group_order (inl (Gx, Gy)) = inr tt.
Proof. Decidable.vm_decide. Qed.

Lemma order_G : W.eq (Wmul_pos p256_group_order Gpt) W.zero.
Proof.
  cbv [W.eq]. rewrite coord_mul_pos.
  cbv [Gpt W.coordinates]. rewrite order_G_raw.
  cbv [W.zero W.coordinates]. exact I.
Qed.


(* ---------- the order of a point divides p256_group_order ---------- *)

Lemma Wmul_gcd (l : Z) (P : Wpoint) :
  W.mul l P = W.zero ->
  W.mul (Z.pos p256_group_order) P = W.zero ->
  W.mul (Z.gcd l (Z.pos p256_group_order)) P = W.zero.
Proof.
  intros Hl Hn.
  destruct (Znumtheory.Zis_gcd_bezout l (Z.pos p256_group_order)
              (Z.gcd l (Z.pos p256_group_order))
              (Znumtheory.Zgcd_is_gcd l (Z.pos p256_group_order))) as [u v Huv].
  assert (H1 : W.mul (u * l) P = W.zero).
  { replace (u * l) with (l * u) by lia. rewrite <-Wmul_assoc, Hl, Wmul_zero_r. reflexivity. }
  assert (H2 : W.mul (v * Z.pos p256_group_order) P = W.zero).
  { replace (v * Z.pos p256_group_order) with (Z.pos p256_group_order * v) by lia.
    rewrite <-Wmul_assoc, Hn, Wmul_zero_r. reflexivity. }
  rewrite <-Huv, Wmul_add_l, H1, H2, Wadd_0_l. reflexivity.
Qed.

Lemma order_divides (l : Z) (P : Wpoint) :
  W.mul l P = W.zero ->
  W.mul (Z.pos p256_group_order) P = W.zero ->
  P <> W.zero ->
  (Z.pos p256_group_order | l).
Proof.
  intros Hl Hn HP.
  pose proof (Wmul_gcd l P Hl Hn) as Hg.
  pose proof (Z.gcd_nonneg l (Z.pos p256_group_order)) as Hnn.
  pose proof (Z.gcd_divide_r l (Z.pos p256_group_order)) as Hdr.
  pose proof (Z.gcd_divide_l l (Z.pos p256_group_order)) as Hdl.
  pose proof (Pos2Z.is_pos p256_group_order) as Hpos.
  destruct (Znumtheory.prime_divisors _ prime_order _ Hdr) as [E|[E|[E|E]]].
  { exfalso; lia. }
  { exfalso. apply HP. rewrite <-(Wmul_1_l P), <-E. exact Hg. }
  { rewrite <-E. exact Hdl. }
  { exfalso; lia. }
Qed.


(* ---------- x^3 + a*x + b has no root in F p256 ---------- *)

Definition qmul (u v : F p256 * F p256 * F p256) : F p256 * F p256 * F p256 :=
  match u, v with
  | (u0, u1, u2), (v0, v1, v2) =>
      ((u0*v0 - b*(u1*v2+u2*v1))%F,
       (u0*v1+u1*v0 - a*(u1*v2+u2*v1) - b*(u2*v2))%F,
       (u0*v2+u1*v1+u2*v0 - a*(u2*v2))%F)
  end.

Definition qeval (c : F p256) (u : F p256 * F p256 * F p256) : F p256 :=
  match u with (u0, u1, u2) => (u0 + u1*c + u2*(c*c))%F end.

Fixpoint qpow (n : positive) (u : F p256 * F p256 * F p256) : F p256 * F p256 * F p256 :=
  match n with
  | xH => u
  | xO m => let t := qpow m u in qmul t t
  | xI m => let t := qpow m u in qmul u (qmul t t)
  end.

Lemma qeval_mul (c : F p256) (Hc : (c*(c*c) + a*c + b = 0)%F) (u v : F p256*F p256*F p256) :
  qeval c (qmul u v) = (qeval c u * qeval c v)%F.
Proof.
  destruct u as [[u0 u1] u2], v as [[v0 v1] v2]; cbv [qmul qeval].
  transitivity ((u0 + u1*c + u2*(c*c)) * (v0 + v1*c + v2*(c*c))
                - ((u1*v2+u2*v1) + (u2*v2)*c) * (c*(c*c) + a*c + b))%F.
  { ring. }
  { rewrite Hc. ring. }
Qed.

Lemma qeval_pow (c : F p256) (Hc : (c*(c*c) + a*c + b = 0)%F)
      (n : positive) (u : F p256*F p256*F p256) :
  qeval c (qpow n u) = F.pow (qeval c u) (N.pos n).
Proof.
  induction n as [n IH|n IH|]; cbn [qpow].
  { rewrite !(qeval_mul c Hc), IH.
    replace (N.pos n~1) with (1 + (N.pos n + N.pos n))%N by lia.
    rewrite !F.pow_add_r, F.pow_1_r. reflexivity. }
  { rewrite (qeval_mul c Hc), IH.
    replace (N.pos n~0) with (N.pos n + N.pos n)%N by lia.
    rewrite F.pow_add_r. reflexivity. }
  { rewrite F.pow_1_r. reflexivity. }
Qed.

Lemma F_pow_p (x : F p256) : F.pow x (N.pos p256) = x.
Proof.
  destruct (dec (x = F.zero)) as [->|Hx0].
  { apply F.pow_0_l; discriminate. }
  apply F.eq_to_Z_iff. rewrite F.to_Z_pow.
  pose proof (F.to_Z_range x p256_pos) as Hr.
  assert (Hnz : F.to_Z x mod Z.pos p256 <> 0).
  { rewrite Z.mod_small by lia. apply F.to_Z_nonzero; assumption. }
  pose proof (NumTheoryUtil.fermat_little (Z.pos p256) prime_p256 (F.to_Z x) Hnz) as Hf.
  change (Z.of_N (N.pos p256)) with (Z.pos p256).
  replace (Z.pos p256) with ((Z.pos p256 - 1) + 1) at 1 by lia.
  rewrite Z.pow_add_r, Z.pow_1_r by lia.
  rewrite Zmult_mod, Hf, Z.mul_1_l, Zmod_mod, Z.mod_small by lia.
  reflexivity.
Qed.


Definition R0 : F p256 :=
  F.of_Z p256 0x92e088642d3312c097d5943a147b76e7b494e0924f03d682e5350a345a27381d.
Definition R1 : F p256 :=
  F.of_Z p256 0x1b6b65e0dba268d6bf72f99fba65e1bf30f126868605e87e9d516f57ef5dd84c.
Definition R2 : F p256 :=
  F.of_Z p256 0x368fbbcd696676a0341535e2f5c2448c25b58fb7587e14be8d657ae5d2ec63f1.
Definition Acst : F p256 :=
  F.of_Z p256 0xadbdce5c6d18c57cc1a71320d0ce5ac26d2c8c6d6dee4684280bb1f831e6771b.
Definition Bcst : F p256 :=
  F.of_Z p256 0xa3af33683c3363e09c3fa1a8e146cda47120af26097a3e3ba83070b178c52bd3.
Definition Ccst : F p256 :=
  F.of_Z p256 0x1e61b8afa478f911d9e2e2b5d28a72d3c88fa851c202208054b0315e9698aec2.

Lemma qpow_value : qpow p256 (F.zero, F.one, F.zero) = (R0, R1, R2).
Proof. Decidable.vm_decide. Qed.

Lemma AB_value :
  (R2*(R2*a - R0) + (R1 - F.one)*(R1 - F.one) = Acst)%F
  /\ (R2*R2*b + (R1 - F.one)*R0 = Bcst)%F.
Proof. Decidable.vm_decide. Qed.

Lemma Acst_nonzero : Acst <> F.zero.
Proof. Decidable.vm_decide. Qed.

Lemma Ccst_value : (Acst * Ccst + Bcst = 0)%F.
Proof. Decidable.vm_decide. Qed.

Lemma Ccst_not_root : (Ccst*(Ccst*Ccst) + a*Ccst + b <> 0)%F.
Proof. Decidable.vm_decide. Qed.

Lemma no_root (c : F p256) : (c*(c*c) + a*c + b = 0)%F -> False.
Proof.
  intros Hc.
  pose proof (qeval_pow c Hc p256 (F.zero, F.one, F.zero)) as Hp.
  rewrite qpow_value in Hp. cbv [qeval] in Hp.
  assert (Hq : (F.zero + F.one*c + F.zero*(c*c) = c)%F) by ring.
  rewrite Hq, F_pow_p in Hp.
  assert (Hg : (R2*(c*c) + (R1 - F.one)*c + R0 = 0)%F).
  { transitivity ((R0 + R1*c + R2*(c*c)) - c)%F; [ring|]. rewrite Hp. ring. }
  destruct AB_value as [HA HB].
  assert (E4 : (Acst * c + Bcst = 0)%F).
  { rewrite <-HA, <-HB.
    transitivity ((R2*R2)*(c*(c*c) + a*c + b)
                  + (F.opp (R2*c) + (R1 - F.one))*(R2*(c*c) + (R1 - F.one)*c + R0))%F.
    { ring. }
    { rewrite Hc, Hg. ring. } }
  assert (Hz : (Acst * (c - Ccst) = 0)%F).
  { transitivity ((Acst*c + Bcst) - (Acst*Ccst + Bcst))%F; [ring|].
    rewrite E4, Ccst_value. ring. }
  assert (Hcc : c = Ccst).
  { destruct (proj1 (Ring.zero_product_iff_zero_factor Acst ((c - Ccst)%F)) Hz) as [E|E].
    { exfalso; apply Acst_nonzero; exact E. }
    { apply (proj1 (Ring.sub_zero_iff c Ccst)); exact E. } }
  apply Ccst_not_root. rewrite <-Hcc. exact Hc.
Qed.


(* ---------- putting it together: every point is killed by p256_group_order ---------- *)

Lemma Wall_pos : 0 < Z.of_nat (length Wall).
Proof.
  destruct Wall as [|Q l] eqn:E.
  { exfalso. pose proof (Wall_In W.zero) as H. rewrite E in H. exact H. }
  { cbn [length]. lia. }
Qed.

Lemma Gpt_nonzero : Gpt <> W.zero.
Proof.
  intro E.
  assert (H : W.coordinates Gpt = W.coordinates W.zero) by (rewrite E; reflexivity).
  cbv [Gpt W.zero W.coordinates] in H. discriminate H.
Qed.

Lemma n_divides_card : (Z.pos p256_group_order | Z.of_nat (length Wall)).
Proof.
  apply (order_divides _ Gpt).
  { apply Wmul_card_zero. }
  { rewrite <-Wmul_pos_correct. apply W_eq_iff. exact order_G. }
  { apply Gpt_nonzero. }
Qed.

Lemma size_fact : 2 * Z.pos p256 + 1 < 3 * Z.pos p256_group_order.
Proof. Decidable.vm_decide. Qed.

Lemma two_n_zero (P : Wpoint) : W.mul (2 * Z.pos p256_group_order) P = W.zero.
Proof.
  destruct n_divides_card as [k Hk].
  pose proof Wall_length. pose proof Wall_pos. pose proof size_fact.
  pose proof (Pos2Z.is_pos p256_group_order).
  assert (k = 1 \/ k = 2) as [Hk1|Hk1] by nia.
  { replace (2 * Z.pos p256_group_order) with (Z.pos p256_group_order * 2) by lia.
    rewrite <-Wmul_assoc.
    replace (Z.pos p256_group_order) with (Z.of_nat (length Wall)) by lia.
    rewrite Wmul_card_zero, Wmul_zero_r. reflexivity. }
  { replace (2 * Z.pos p256_group_order) with (Z.of_nat (length Wall)) by lia.
    apply Wmul_card_zero. }
Qed.

Lemma two_neq_zero : @F.add p256 F.one F.one <> F.zero.
Proof. Decidable.vm_decide. Qed.

Lemma two_torsion (R : Wpoint) : W.add R R = W.zero -> R = W.zero.
Proof.
  intros H2. destruct R as [[[x y]|[]] pf].
  2: { apply W_point_eq; reflexivity. }
  exfalso.
  assert (Hc : W.coordinates (W.add (exist _ (inl (x,y)) pf) (exist _ (inl (x,y)) pf)) = inr tt)
    by (rewrite H2; reflexivity).
  cbv [W.add W.coordinates] in Hc.
  destruct (dec (x = x)) as [_|N]; [|apply N; reflexivity].
  destruct (dec (y = F.opp y)) as [Hy|Hy]; [|discriminate Hc].
  assert (Hy0 : y = F.zero).
  { pose proof two_neq_zero as Hne.
    assert (H2y : ((F.one + F.one) * y = 0)%F).
    { transitivity (y + y)%F; [ring|]. rewrite Hy at 2. ring. }
    destruct (proj1 (Ring.zero_product_iff_zero_factor (F.one + F.one)%F y) H2y) as [E|E].
    { exfalso; apply Hne; exact E. }
    { exact E. } }
  apply (no_root x). rewrite <-pf, Hy0. ring.
Qed.

Lemma n_mul_zero (P : Wpoint) : W.mul (Z.pos p256_group_order) P = W.zero.
Proof.
  apply two_torsion. rewrite <-Wmul_add_l.
  replace (Z.pos p256_group_order + Z.pos p256_group_order)
    with (2 * Z.pos p256_group_order) by lia.
  apply two_n_zero.
Qed.



End P256Order.

Lemma p256_mul_mod_n (a b : Z) (P : Wpoint) :
  ~ W.eq P W.zero ->
  W.eq (W.mul a P) (W.mul b P) <->
  a mod p256_group_order = b mod p256_group_order.
Proof.
  rewrite P256Order.W_eq_iff; intros HP.
  split.
  { intros H; apply P256Order.W_eq_iff in H.
    assert (Hsub : W.mul (a - b)%Z P = W.zero).
    { rewrite P256Order.Wmul_sub_l, H, P256Order.Wadd_opp_r. reflexivity. }
    destruct (P256Order.order_divides (a - b)%Z P Hsub (P256Order.n_mul_zero P) HP)
      as [k Hk].
    replace a with (b + k * Z.pos p256_group_order)%Z by lia.
    apply Z_mod_plus_full. }
  { intros Hmod. apply P256Order.W_eq_iff.
    assert (Hn0 : Z.pos p256_group_order <> 0%Z) by lia.
    pose proof (@ScalarMult.scalarmult_mod_order Wpoint W.eq W.add W.zero W.opp _ W.mul
                  P256Order.Wmul_is_scalarmult (Z.pos p256_group_order) P Hn0
                  (proj2 (P256Order.W_eq_iff _ _) (P256Order.n_mul_zero P))) as Hm.
    pose proof (Hm a) as Ha; pose proof (Hm b) as Hb.
    apply P256Order.W_eq_iff in Ha; apply P256Order.W_eq_iff in Hb.
    rewrite <-Ha, <-Hb, Hmod. reflexivity. }
Qed.
