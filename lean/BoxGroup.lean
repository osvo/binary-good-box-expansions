import BoxPersistence

/-! Group four ordered panels. If all four are mixed, a smaller query
already has two answers on their common enclosing panel. -/
open Finset
namespace GoodBox

variable {k m : ℕ} {F : Frame k m} {B : Panel} {S : Finset (Fin k)}
  {a p q : Word k} {t v : ℕ} {r u : Off k}

def Before (A D : Panel) : Prop := A.last ≤ D.first ∧ A.hi < D.lo

def outer (A D : Panel) : Panel := ⟨A.first,D.last,A.lo,D.hi⟩

def Ordered {n : ℕ} (f : Fin n → Panel) (k m : ℕ) : Prop :=
  (∀ j, Span (f j) k m) ∧ ∀ i j, i < j → Before (f i) (f j)

theorem outer_valid {A D : Panel} (ha : Span A k m) (hd : Span D k m)
    (ad : Before A D) : Span (outer A D) k m := by
  unfold Span at *
  unfold Before at ad
  simp only [outer]
  omega

theorem between_hit {A D : Panel} (ha : Span A k m) (hd : Span D k m)
    (ab : Before A B) (bd : Before B D) (x : Hit F B S a t r p) :
    Hit F (outer A D) S a t r p ∧ Inner (outer A D) r := by
  have h := x.time
  unfold Span at ha hd
  unfold Time at h
  unfold Before at ab bd
  have hh : Inner (outer A D) r := by
    intro i
    have := x.bounds i
    simp only [outer]
    omega
  refine ⟨⟨?_,x.valid,?_,x.clean,x.win⟩,hh⟩
  · unfold Time outer; simp only; omega
  · intro i
    have := hh i
    omega

theorem mixed_witness (mx : Mixed F B S a) (w : Bool) :
    ∃ t r p, Hit F B S a t r p ∧ F.side p = w := by
  obtain ⟨v,u,q,l,s,z,x,y,hd⟩ := mx
  by_cases h : F.side q = w
  · exact ⟨v,u,q,x,h⟩
  · exact ⟨l,s,z,y,bit_complement hd.symm (Ne.symm h)⟩

theorem four_rule {A C D : Panel} (ha : Span A k m) (hd : Span D k m)
    (ab : Before A B) (ac : Before A C) (ad : Before A D)
    (bc : Before B C) (bd : Before B D) (cd : Before C D)
    (hb : Mixed F B S a) (hc : Mixed F C S a) :
    ∃ T : Finset (Fin k), T ⊂ S ∧ ∃ b, Mixed F (outer A D) T b := by
  by_contra h
  have hr : Rigid F (outer A D) S :=
    fun T ht b hmx ↦ h ⟨T,ht,b,hmx⟩
  have hs := outer_valid ha hd ad
  have mx : Mixed F (outer A D) S a := by
    obtain ⟨t,r,p,v,u,q,x,y,he⟩ := hb
    exact ⟨t,r,p,v,u,q,(between_hit ha hd ab bd x).1,(between_hit ha hd ab bd y).1,he⟩
  obtain ⟨p,q,i,z⟩ := axis_exists hs hr mx
  obtain ⟨t,r,w,x,hx⟩ := mixed_witness hb (F.side p)
  obtain ⟨v,u,w',y,hy⟩ := mixed_witness hc (F.side q)
  obtain ⟨x',hri⟩ := between_hit ha hd ab bd x
  have y' := (between_hit ha hd ac cd y).1
  have he : w = p := (z.only x').resolve_right (fun eq ↦ z.diff (hx.symm.trans (congrArg F.side eq)))
  subst w
  have tt := le_trans x.time.2 (le_trans bc.1 y.time.1)
  have tu := le_trans (x.bounds i).2 (le_trans bc.2.le (y.bounds i).1)
  have hw := persistence hs z x' hri y' tt tu
  exact z.diff ((congrArg F.side hw.symm).trans hy)

variable {n : ℕ}

def idx4 (j : Fin (n/4)) (b : ℕ) (h : b < 4) : Fin n :=
  ⟨4*j.val+b,by omega⟩

def grouped (f : Fin n → Panel) (j : Fin (n/4)) : Panel :=
  outer (f (idx4 j 0 (by decide))) (f (idx4 j 3 (by decide)))

theorem idx4_lt {j : Fin (n/4)} {a b : ℕ} (h : a < b) (hb : b < 4) :
    idx4 j a (lt_trans h hb) < idx4 j b hb := by
  change 4*j.val+a < 4*j.val+b
  omega

theorem grouped_order {f : Fin n → Panel} (hf : Ordered f k m) :
    Ordered (grouped f) k m := by
  constructor
  · intro j
    exact outer_valid (hf.1 _) (hf.1 _) (hf.2 _ _ (idx4_lt (by decide) (by decide)))
  · intro i j h
    have hh : idx4 i 3 (by decide) < idx4 j 0 (by decide) := by
      change 4*i.val+3 < 4*j.val+0
      omega
    exact hf.2 _ _ hh

theorem grouped_smaller {f : Fin n → Panel} (hf : Ordered f k m)
    (hm : ∀ j, Mixed F (f j) S a) (j : Fin (n/4)) :
    ∃ T : Finset (Fin k), T ⊂ S ∧ ∃ b, Mixed F (grouped f j) T b := by
  refine four_rule (B := f (idx4 j 1 (by decide))) (C := f (idx4 j 2 (by decide)))
    (hf.1 _) (hf.1 _) ?_ ?_ ?_ ?_ ?_ ?_ (hm _) (hm _)
  all_goals apply hf.2; apply idx4_lt; decide

end GoodBox
