import BoxGroup
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Count ordered panels by induction on the number of moving coordinates. -/
open Finset
namespace GoodBox

variable {k m : ℕ} {F : Frame k m} {B : Panel} {S : Finset (Fin k)}
  {a p q : Word k} {t v : ℕ} {r u : Off k}

variable {n : ℕ} {f : Fin n → Panel}

theorem cover_count {α : Type} [Fintype α] (hf : Ordered f k m)
    (R : α → Panel → Prop) (cover : ∀ j, ∃ x, R x (f j)) (d : ℕ)
    (bound : ∀ (x : α) {l : ℕ} (g : Fin l → Panel), Ordered g k m →
      (∀ j, R x (g j)) → l ≤ d) : n ≤ Fintype.card α * d := by
  classical
  let T (x : α) : Finset (Fin n) := univ.filter fun j ↦ R x (f j)
  have hT (x : α) : (T x).card ≤ d := by
    let emb : Fin (T x).card ↪o Fin n := (T x).orderEmbOfFin rfl
    exact bound x (fun j ↦ f (emb j))
      ⟨fun j ↦ hf.1 _, fun i j he ↦ hf.2 _ _ (emb.lt_iff_lt.mpr he)⟩
      (fun j ↦ (mem_filter.mp ((T x).orderEmbOfFin_mem rfl j)).2)
  have hu : (univ : Finset (Fin n)) ⊆ (univ : Finset α).biUnion T := by
    intro j _
    obtain ⟨x,hx⟩ := cover j
    exact mem_biUnion.mpr ⟨x,mem_univ _,mem_filter.mpr ⟨mem_univ _, hx⟩⟩
  calc
    n = (univ : Finset (Fin n)).card := (card_fin n).symm
    _ ≤ _ := card_le_card hu
    _ ≤ ∑ x : α, (T x).card := card_biUnion_le
    _ ≤ ∑ _ : α, d := sum_le_sum (fun x _ ↦ hT x)
    _ = _ := by rw [sum_const, card_univ,Nat.nsmul_eq_mul]

abbrev Test (k : ℕ) := Finset (Fin k) × Word k

def budget (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | s+1 => 4 * ((2^k * 2^k) * budget k s) + 3

theorem total_tests (k : ℕ) : Fintype.card (Test k) = 2^k * 2^k := by
  unfold Test
  rw [Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,card_word]

theorem count_mixed (s : ℕ) (hs : S.card ≤ s) (hf : Ordered f k m)
    (hm : ∀ j, Mixed F (f j) S a) : n ≤ budget k s := by
  induction s generalizing S a n with
  | zero =>
    have h0 : S = ∅ := card_eq_zero.mp (by omega)
    subst S
    by_cases hn : n = 0
    · simp [hn]
    obtain ⟨t,r,p,v,u,q,x,y,hd⟩ := hm ⟨0,by omega⟩
    have he : p = q := by
      funext i
      exact (fixed_bit x (notMem_empty _)).trans (fixed_bit y (notMem_empty _)).symm
    exact (hd (congrArg F.side he)).elim
  | succ s ih =>
    let R : Test k → Panel → Prop := fun c D ↦ c.1 ⊂ S ∧ Mixed F D c.1 c.2
    have cover : ∀ j, ∃ c, R c (grouped f j) := by
      intro j
      obtain ⟨T,ht,b,hb⟩ := grouped_smaller hf hm j
      exact ⟨(T,b),ht,hb⟩
    have small : ∀ (c : Test k) {l : ℕ} (g : Fin l → Panel), Ordered g k m →
        (∀ j, R c (g j)) → l ≤ budget k s := by
      intro c l g hg hr
      by_cases hl : l = 0
      · simp [hl]
      have hlt := card_lt_card (hr ⟨0,by omega⟩).1
      exact ih (S := c.1) (a := c.2) (by omega) hg (fun j ↦ (hr j).2)
    have hc := cover_count (grouped_order hf) R cover _ small
    rw [total_tests] at hc
    rw [budget]
    omega

end GoodBox
