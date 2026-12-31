import BoxAxis

/-! Persistence on the middle range of offsets. -/
open Finset
namespace GoodBox

variable {k m : ℕ} {F : Frame k m} {B : Panel} {S : Finset (Fin k)}
  {a p q : Word k} {t v : ℕ} {r u : Off k}

variable {i : Fin k} {s : ℕ} {w : Word k}

def Safe {k m : ℕ} (F : Frame k m) (B : Panel) (S : Finset (Fin k)) (a p q : Word k)
    (i : Fin k) (t s : ℕ) : Prop :=
  (Flex F B S a t → F.z t p i + F.z t q i < 2 * (t + s)) ∧
  (¬ Flex F B S a t → ∀ r w, Hit F B S a t r w → w = p)

theorem safe_from (z : Axis F B S a p q i) (x : Hit F B S a t r p)
    (hr : r i ≤ s) : Safe F B S a p q i t s := by
  constructor
  · intro hf
    have ha := (moving_bit x z.mem).not.mp z.high
    have hc := x.clean i p
    have hn := z.close hf
    unfold Near at hn
    omega
  · intro nf u w hu
    have he := not_flexible nf x hu
    rcases z.only hu with h|h
    · exact h
    · rw [h] at he
      exact (z.diff he).elim

theorem safe_to (z : Axis F B S a p q i) (h : Safe F B S a p q i t s)
    (x : Hit F B S a t r w) (hr : s ≤ r i) : w = p := by
  by_cases hf : Flex F B S a t
  · rcases z.only x with he|he
    · exact he
    subst w
    have ha := (moving_bit x z.mem).mp z.low
    have hh := h.1 hf
    have hn := z.close hf
    unfold Near at hn
    omega
  · exact h.2 hf _ _ x

theorem propagate (hs : Span B k m) (z : Axis F B S a p q i)
    (l : B.lo + buffer k ≤ s) (u : s + buffer k ≤ B.hi)
    (ht : Time B t) (ht' : Time B (t+1))
    (h : Safe F B S a p q i t s) : Safe F B S a p q i (t+1) s := by
  have follow {r : Off k} {v : Word k}
      (x : Hit F B S a t r p) (y : Hit F B S a (t+1) r v) : v = p := by
    have he := transport x y
    rcases z.only y with h1|h1
    · exact h1
    · rw [h1] at he
      exact (z.diff he).elim
  by_cases hf : Flex F B S a t
  · constructor
    · intro hg
      have h₁ := z.close hf
      have h₂ := z.close hg
      have prev := h.1 hf
      obtain ⟨b,hb⟩ := F.stay t (span_valid hs ht) (span_valid hs ht')
      unfold Near at h₁ h₂
      by_cases he : F.side p = b
      · have hsame := congrFun (hb p he) i
        omega
      · have hsame := congrFun (hb q (bit_complement z.diff.symm (Ne.symm he))) i
        omega
    · intro hn r w x
      obtain ⟨r',a',b',ha,hb,hu⟩ :=
        common_hits F S a hs ht ht' s (by omega) (by omega)
      have h1 := safe_to z h ha (hu i).1
      subst a'
      have h2 := follow ha hb
      subst b'
      have he := not_flexible hn hb x
      rcases z.only x with hh|hh
      · exact hh
      · rw [hh] at he
        exact (z.diff he).elim
  · obtain ⟨r',a',b',ha,hb,hu⟩ :=
      common_hits F S a hs ht ht' B.lo le_rfl (by omega)
    have h1 := h.2 hf _ _ ha
    subst a'
    have h2 := follow ha hb
    subst b'
    exact safe_from z hb (le_trans (hu i).2.le l)

theorem persistence (hs : Span B k m) (z : Axis F B S a p q i)
    (x : Hit F B S a t r p) (hr : Inner B r)
    (y : Hit F B S a v u w) (htv : t ≤ v) (hru : r i ≤ u i) : w = p := by
  have hstart := x.time
  have hend := y.time
  suffices h : ∀ l, t ≤ l → l ≤ B.last → Safe F B S a p q i l (r i) from
    safe_to z (h v htv hend.2) y hru
  intro l hl
  induction l, hl using Nat.le_induction with
  | base => exact fun _ ↦ safe_from z x le_rfl
  | succ l hl ih =>
    intro hb
    have t₁ : Time B l := ⟨le_trans hstart.1 hl, by omega⟩
    have t₂ : Time B (l+1) := ⟨by have := t₁.1; omega,hb⟩
    exact propagate hs z (hr i).1 (hr i).2 t₁ t₂ (ih t₁.2)

end GoodBox
