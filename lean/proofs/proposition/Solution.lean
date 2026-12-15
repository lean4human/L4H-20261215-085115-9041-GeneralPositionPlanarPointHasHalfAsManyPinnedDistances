/-
SPDX-License-Identifier: Apache-2.0
Attribution: The Formal Conjectures Authors.

Adapted from FormalConjectures/ErdosProblems/1082.lean, lines 21–26 and 38–303,
at google-deepmind/formal-conjectures commit 0aca4d71095301c0fd2dca32611b7addb2ea735c.
https://github.com/google-deepmind/formal-conjectures/blob/0aca4d71095301c0fd2dca32611b7addb2ea735c/FormalConjectures/ErdosProblems/1082.lean

This adaptation retains the Harborth coordinates and finite checks, uses
Mathlib's Euclidean space directly, and specializes the disproof to the frozen
Lean4Human target. The full Apache-2.0 license accompanies this file at the repository root (LICENSE).
-/
import Target

private abbrev HarborthPlane := EuclideanSpace ℝ (Fin 2)
private abbrev zPt := (ℤ × ℤ) × (ℤ × ℤ)

private noncomputable def toReal (c : ℤ × ℤ) : ℝ := c.1 + c.2 * Real.sqrt 3

private noncomputable def toPt (p : zPt) : HarborthPlane :=
  WithLp.toLp 2 ![toReal p.1, toReal p.2]

private def zAdd (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 + b.1, a.2 + b.2)
private def zSub (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 - b.1, a.2 - b.2)
private def zMul (a b : ℤ × ℤ) : ℤ × ℤ :=
  (a.1 * b.1 + 3 * a.2 * b.2, a.1 * b.2 + a.2 * b.1)

private def cross (p q r : zPt) : ℤ × ℤ :=
  zSub (zMul (zSub q.1 p.1) (zSub r.2 p.2)) (zMul (zSub q.2 p.2) (zSub r.1 p.1))

private def is_safe (c : ℤ × ℤ) : Bool :=
  c.1 * c.1 != 3 * c.2 * c.2

private def zEq (a b : ℤ × ℤ) : Bool :=
  a.1 == b.1 && a.2 == b.2

private def zPtEq (p q : zPt) : Bool :=
  zEq p.1 q.1 && zEq p.2 q.2

private def check_triple (p q r : zPt) : Bool :=
  is_safe (cross p q r)

private def all_triples_safe (l : List zPt) : Bool :=
  l.all fun p =>
    l.all fun q =>
      l.all fun r =>
        zPtEq p q || zPtEq q r || zPtEq p r || check_triple p q r

private def pt1 : zPt := ((2, 0), (0, 0))
private def pt2 : zPt := ((-2, 0), (0, 0))
private def pt3 : zPt := ((0, 0), (2, 0))
private def pt4 : zPt := ((0, 0), (-2, 0))
private def qt1 : zPt := ((1, 1), (1, 1))
private def qt2 : zPt := ((-1, -1), (1, 1))
private def qt3 : zPt := ((-1, -1), (-1, -1))
private def qt4 : zPt := ((1, 1), (-1, -1))

private def all_pts : List zPt := [pt1, pt2, pt3, pt4, qt1, qt2, qt3, qt4]

private theorem all_pts_safe_eq : all_triples_safe all_pts = true := by decide

private def dist_sq (p q : zPt) : ℤ × ℤ :=
  zAdd (zMul (zSub q.1 p.1) (zSub q.1 p.1)) (zMul (zSub q.2 p.2) (zSub q.2 p.2))

private def insert_z (c : ℤ × ℤ) (l : List (ℤ × ℤ)) : List (ℤ × ℤ) :=
  if l.any (fun x => zEq x c) then l else c :: l

private def distinct_dists (p : zPt) (l : List zPt) : List (ℤ × ℤ) :=
  l.foldl (fun acc q => insert_z (dist_sq p q) acc) []

private def check_distances (l : List zPt) : Bool :=
  l.all fun p =>
    let len := (distinct_dists p l).length
    len == 1 || len == 2 || len == 3 || len == 4

private theorem all_pts_dist_eq : check_distances all_pts = true := by decide

private theorem zEq_eq_true (a b : ℤ × ℤ) : zEq a b = true ↔ a = b := by
  simp [zEq, Prod.ext_iff]

private theorem zPtEq_eq_true (p q : zPt) : zPtEq p q = true ↔ p = q := by
  simp only [zPtEq, Bool.and_eq_true_iff, zEq_eq_true, Prod.ext_iff]

private theorem toReal_inj : Function.Injective toReal := by
  intro a b hab
  have hcoeff : a.2 = b.2 := by
    by_contra h
    have hirr := Nat.prime_three.irrational_sqrt.intCast_mul (sub_ne_zero.mpr h)
    apply hirr.ne_int (b.1 - a.1)
    unfold toReal at hab
    push_cast
    linear_combination hab
  refine Prod.ext ?_ hcoeff
  unfold toReal at hab
  rw [hcoeff] at hab
  exact_mod_cast (add_right_cancel hab)

private theorem toPt_inj : Function.Injective toPt := by
  intro p q h
  have hx := congrArg (fun a : HarborthPlane => a 0) h
  have hy := congrArg (fun a : HarborthPlane => a 1) h
  change toReal p.1 = toReal q.1 at hx
  change toReal p.2 = toReal q.2 at hy
  exact Prod.ext (toReal_inj hx) (toReal_inj hy)

private noncomputable def cex_points : Finset HarborthPlane :=
  (all_pts.map toPt).toFinset

private theorem mem_cex_points_iff (x : HarborthPlane) :
    x ∈ cex_points ↔ ∃ p ∈ all_pts, x = toPt p := by
  simp only [cex_points, List.mem_toFinset, List.mem_map, eq_comm]

private theorem cex_card : cex_points.card = 8 := by
  have h : all_pts.Nodup := by decide
  change ((all_pts.map toPt).toFinset).card = 8
  calc
    _ = (all_pts.map toPt).length := List.toFinset_card_of_nodup (List.Nodup.map toPt_inj h)
    _ = all_pts.length := List.length_map _
    _ = 8 := rfl

private theorem toReal_zAdd (a b : ℤ × ℤ) : toReal (zAdd a b) = toReal a + toReal b := by
  simp only [toReal, zAdd, Int.cast_add]
  ring

private theorem toReal_zSub (a b : ℤ × ℤ) : toReal (zSub a b) = toReal a - toReal b := by
  simp only [toReal, zSub, Int.cast_sub]
  ring

private theorem toReal_zMul (a b : ℤ × ℤ) : toReal (zMul a b) = toReal a * toReal b := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [toReal, zMul]
  push_cast
  linear_combination -(a.2 : ℝ) * (b.2 : ℝ) * hs

private theorem dist_sq_eq (p q : zPt) :
    dist (toPt p) (toPt q) ^ 2 = toReal (dist_sq p q) := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]
  change (toReal p.1 - toReal q.1) ^ 2 + (toReal p.2 - toReal q.2) ^ 2 = _
  simp only [dist_sq, toReal_zAdd, toReal_zSub, toReal_zMul]
  ring

private theorem cross_real_eq_det (p q r : zPt) :
    toReal (cross p q r) =
      (toReal q.1 - toReal p.1) * (toReal r.2 - toReal p.2) -
      (toReal q.2 - toReal p.2) * (toReal r.1 - toReal p.1) := by
  simp only [cross, toReal_zSub, toReal_zMul]

private theorem toReal_ne_zero_of_safe (c : ℤ × ℤ) (hsafe : is_safe c = true) :
    toReal c ≠ 0 := by
  intro hz
  have h0 : toReal (0, 0) = 0 := by simp [toReal]
  have hc : c = (0, 0) := toReal_inj (hz.trans h0.symm)
  simp [hc, is_safe] at hsafe

private theorem det_ne_zero_of_safe (p q r : zPt) (hsafe : check_triple p q r = true) :
    (toPt q 0 - toPt p 0) * (toPt r 1 - toPt p 1) -
      (toPt q 1 - toPt p 1) * (toPt r 0 - toPt p 0) ≠ 0 := by
  have h := toReal_ne_zero_of_safe (cross p q r) hsafe
  rw [cross_real_eq_det] at h
  exact h

private theorem det_zero_of_collinear (A B C : HarborthPlane)
    (h : Collinear ℝ ({A, B, C} : Set HarborthPlane)) :
    (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) = 0 := by
  have hA : A ∈ ({A, B, C} : Set HarborthPlane) := by simp
  rcases (collinear_iff_of_mem hA).mp h with ⟨v, hv⟩
  obtain ⟨b, hb⟩ := hv B (by simp)
  obtain ⟨c, hc⟩ := hv C (by simp)
  rw [hb, hc]
  simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_right]
  ring

private theorem safe_implies_not_collinear (p q r : zPt)
    (hsafe : check_triple p q r = true) :
    ¬ Collinear ℝ ({toPt p, toPt q, toPt r} : Set HarborthPlane) :=
  fun hc => det_ne_zero_of_safe p q r hsafe (det_zero_of_collinear _ _ _ hc)

private theorem check_triple_of_all_safe (p q r : zPt)
    (hp : p ∈ all_pts) (hq : q ∈ all_pts) (hr : r ∈ all_pts)
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) :
    check_triple p q r = true := by
  have hAll := all_pts_safe_eq
  unfold all_triples_safe at hAll
  have hP := List.all_eq_true.mp hAll p hp
  have hQ := List.all_eq_true.mp hP q hq
  have hTriple := List.all_eq_true.mp hQ r hr
  simpa only [Bool.or_eq_true_iff, zPtEq_eq_true, hpq, hqr, hpr, false_or] using hTriple

private theorem cex_nontrilinear :
    ∀ x ∈ (cex_points : Set HarborthPlane), ∀ y ∈ (cex_points : Set HarborthPlane),
    ∀ z ∈ (cex_points : Set HarborthPlane),
      x ≠ y → y ≠ z → x ≠ z → ¬ Collinear ℝ ({x, y, z} : Set HarborthPlane) := by
  intro x hx y hy z hz hxy hyz hxz
  rcases (mem_cex_points_iff x).mp hx with ⟨p, hp, rfl⟩
  rcases (mem_cex_points_iff y).mp hy with ⟨q, hq, rfl⟩
  rcases (mem_cex_points_iff z).mp hz with ⟨r, hr, rfl⟩
  exact safe_implies_not_collinear p q r
    (check_triple_of_all_safe p q r hp hq hr
      (fun he => hxy (congrArg toPt he))
      (fun he => hyz (congrArg toPt he))
      (fun he => hxz (congrArg toPt he)))

private theorem distinct_dists_length_le_4 (p : zPt) (hp : p ∈ all_pts) :
    (distinct_dists p all_pts).length ≤ 4 := by
  have hAll := all_pts_dist_eq
  unfold check_distances at hAll
  have hLength := List.all_eq_true.mp hAll p hp
  simp only [Bool.or_eq_true_iff, beq_iff_eq] at hLength
  omega

private theorem mem_insert_z (x c : ℤ × ℤ) (l : List (ℤ × ℤ)) :
    x ∈ insert_z c l ↔ x = c ∨ x ∈ l := by
  unfold insert_z
  split
  · rename_i h
    rcases List.any_eq_true.mp h with ⟨y, hy, hyc⟩
    have hc : c ∈ l := (zEq_eq_true y c).mp hyc ▸ hy
    refine ⟨Or.inr, ?_⟩
    rintro (rfl | hx)
    · exact hc
    · exact hx
  · exact List.mem_cons

private theorem dist_sq_mem_fold (p q : zPt) (l : List zPt) (acc : List (ℤ × ℤ))
    (h : q ∈ l ∨ dist_sq p q ∈ acc) :
    dist_sq p q ∈ l.foldl (fun acc x => insert_z (dist_sq p x) acc) acc := by
  induction l generalizing acc with
  | nil => simpa using h
  | cons x xs ih =>
    rw [List.foldl_cons]
    apply ih
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr ((mem_insert_z _ _ _).mpr (Or.inl rfl))
      · exact Or.inl h
    · exact Or.inr ((mem_insert_z _ _ _).mpr (Or.inr h))

private theorem dist_sq_mem (p q : zPt) (hq : q ∈ all_pts) :
    dist_sq p q ∈ distinct_dists p all_pts :=
  dist_sq_mem_fold p q all_pts [] (Or.inl hq)

private noncomputable def dist_sq_set (p : zPt) : Finset ℝ :=
  ((distinct_dists p all_pts).map toReal).toFinset

private theorem dist_sq_set_card_le_4 (p : zPt) (hp : p ∈ all_pts) :
    (dist_sq_set p).card ≤ 4 := by
  calc
    (dist_sq_set p).card ≤ ((distinct_dists p all_pts).map toReal).length :=
      List.toFinset_card_le _
    _ = (distinct_dists p all_pts).length := List.length_map _
    _ ≤ 4 := distinct_dists_length_le_4 p hp

private theorem toReal_mem_dist_sq_set (p q : zPt) (hq : q ∈ all_pts) :
    toReal (dist_sq p q) ∈ dist_sq_set p :=
  List.mem_toFinset.mpr (List.mem_map.mpr ⟨dist_sq p q, dist_sq_mem p q hq, rfl⟩)

private theorem dist_sq_mem_set (p : zPt) (x : HarborthPlane) (hx : x ∈ cex_points) :
    dist x (toPt p) ^ 2 ∈ dist_sq_set p := by
  obtain ⟨q, hq, rfl⟩ := (mem_cex_points_iff x).mp hx
  rw [dist_comm (toPt q) (toPt p), dist_sq_eq p q]
  exact toReal_mem_dist_sq_set p q hq

private noncomputable def distinctDistancesFrom (A : Finset HarborthPlane) (a : HarborthPlane) :
    ℕ :=
  (A.image fun x => dist x a).card

private theorem distinctDistancesFrom_le_card_image (A : Finset HarborthPlane)
    (a : HarborthPlane) (S : Finset ℝ) (h : ∀ x ∈ A, dist x a ^ 2 ∈ S) :
    distinctDistancesFrom A a ≤ S.card := by
  unfold distinctDistancesFrom
  apply Finset.card_le_card_of_surjOn Real.sqrt
  intro d hd
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
  exact ⟨dist x a ^ 2, h x hx, Real.sqrt_sq dist_nonneg⟩

private theorem distinct_distances_le (p : zPt) (hp : p ∈ all_pts) :
    distinctDistancesFrom cex_points (toPt p) ≤ 4 :=
  (distinctDistancesFrom_le_card_image cex_points (toPt p) (dist_sq_set p)
    (dist_sq_mem_set p)).trans (dist_sq_set_card_le_4 p hp)

private theorem cex_distances (a : HarborthPlane) (ha : a ∈ cex_points) :
    distinctDistancesFrom cex_points a - 1 < 4 := by
  obtain ⟨p, hp, rfl⟩ := (mem_cex_points_iff a).mp ha
  have hle := distinct_distances_le p hp
  omega

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hA : cex_points.Nonempty := Finset.card_pos.mp (by rw [cex_card]; decide)
  have hTriple : ∀ x ∈ cex_points, ∀ y ∈ cex_points, ∀ z ∈ cex_points,
      x ≠ y → y ≠ z → x ≠ z → ¬ Collinear ℝ ({x, y, z} : Set HarborthPlane) := by
    intro x hx y hy z hz hxy hyz hxz
    exact cex_nontrilinear x (Finset.mem_coe.mpr hx) y (Finset.mem_coe.mpr hy)
      z (Finset.mem_coe.mpr hz) hxy hyz hxz
  obtain ⟨a, ha, hbound⟩ := h cex_points hA hTriple
  have hdist : (cex_points.image fun x => dist x a).card - 1 < 4 := by
    simpa only [distinctDistancesFrom] using cex_distances a ha
  rw [cex_card] at hbound
  exact (not_lt_of_ge hbound) hdist
