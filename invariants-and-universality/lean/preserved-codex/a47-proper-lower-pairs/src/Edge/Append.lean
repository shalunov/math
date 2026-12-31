import Edge.Scan
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted LeastPredecessor.Internal
noncomputable section
namespace Edge
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {F H : Real M → Prop}
open Classical Computes
open FirstJump.Minima.Internal IU8114.Finite
set_option maxHeartbeats 2500000
set_option maxRecDepth 3000

open Directed
variable {φ : Real M → Real M} {D : N M → N M → Real M → Prop}
variable {K : Real M → Real M → Prop}

theorem Presented.pre (p : Presented B F) (v : Scan B φ) :
    Presented B (fun V => F (φ V)) := by
  obtain ⟨D,d,w⟩ := p
  obtain ⟨a,μ,u,h⟩ := v
  let T j t V := ∃ i, i < t ∧ μ i ≤ t ∧ D j i (φ V)
  have r : Stages B T := by
    constructor
    · rintro _ _ _ _ b ⟨i,l,c,g⟩
      exact ⟨i,l,c,d.localAt _ _ _ _ (h _ _ _ (b.mono c)) g⟩
    · rintro _ _ _ b _ ⟨i,l,c,g⟩
      exact ⟨i,tll l b,ll c b,g⟩
    unfold T
    apply checkSome _ ident.right.left
    exact (Check.le (u.ap ident.right) ident.left.right.left).both
      (digits_check d (a (Digits.word ident.left.right.right)) ident.left.left ident.right)
  refine ⟨_,r,fun V => ?_⟩
  apply Iff.trans _ (w _)
  constructor
  · intro s j
    obtain ⟨_,i,_,_,g⟩ := s j
    exact ⟨i,g⟩
  intro s j
  obtain ⟨i,q⟩ := s j
  exact ⟨plus (S i) (μ i),i,tll (next _) (leP _ _),leQ _ _,q⟩

def attach (e : N M) (φ : Real M → Real M) (μ : Fn M)
    (D : N M → N M → Real M → Prop) (j t : N M) (V : Real M) :=
  ∃ w, w < t ∧ lo (hi w) ≤ t ∧ μ (lo w) ≤ t ∧
    writes e (φ V) (lo w) (plus j (lo (hi w))) (sample (hi (hi w))) ∧
    D j (lo (hi w)) (join V (sample (hi (hi w))))

theorem Presented.extend (e : N M) (v : Scan B φ)
    (p : Presented B (fun W => K (fstTape W) (sndTape W))) :
    Presented B (fun V => ∃ Y, LeastPredecessor.Internal.Runs e (φ V) Y ∧ K V Y) := by
  obtain ⟨D,d,w⟩ := p
  obtain ⟨a,μ,u,h⟩ := v
  have r : Stages B (attach e φ μ D) := by
    constructor
    · rintro _ _ _ _ b ⟨z,l,i,c,g,f⟩
      exact ⟨z,l,i,c,g.localize (h _ _ _ (b.mono c)),d.localAt _ _ _ _
        (LeastPredecessor.Internal.weave (b.mono i) (same _ _)) f⟩
    · rintro _ _ _ b _ ⟨z,l,i,c,g,f⟩
      exact ⟨z,tll l b,ll i b,ll c b,g,f⟩
    unfold attach
    apply checkSome _ ident.right.left
    exact (Check.le ident.right.right.left ident.left.right.left).both
      ((Check.le (u.ap ident.right.left) ident.left.right.left).both
        ((writesPC e (a (Digits.word ident.left.right.right)) ident.right.left
          (ident.left.left.add ident.right.right.left) (Digits.word ident.right.right.right)).both
          (digits_check d ((Digits.word ident.left.right.right).weave (Digits.word ident.right.right.right))
            ident.left.left ident.right.right.left)))
  have g (V Y) : lim D (join V Y) ↔ K V Y := by
    simpa only [fst_join,snd_join] using w (join V Y)
  refine ⟨_,r,fun V => ?_⟩
  constructor
  · intro s
    have q (i) : ∃ t Y, writes e (φ V) t (S i) Y := by
      obtain ⟨_,z,_,_,_,b,_⟩ := s (S i)
      exact ⟨_,_,fun _ l => b _ (tll l (leP _ _))⟩
    obtain ⟨Y,b⟩ := CohenInternal.runs_from_prefixes q
    refine ⟨Y,b,(g V Y).mp fun j => ?_⟩
    obtain ⟨_,z,_,_,_,m,f⟩ := s j
    exact ⟨_,d.localAt _ _ _ _ (LeastPredecessor.Internal.weave (same _ _)
      (flip ((m.unique b).mono (leQ _ _)))) f⟩
  rintro ⟨Y,b,c⟩ j
  obtain ⟨i,z⟩ := (g V Y).mpr c j
  obtain ⟨t,m⟩ := Runs.prefix b (plus j i)
  let v := cp t (cp i (Cyl Y (plus j i)))
  refine ⟨plus (S v) (plus i (μ t)),v,tll (next _) (leP _ _),?_⟩
  have y := sample_agrees Y (plus j i)
  simp only [v,lo_cp,hi_cp]
  exact ⟨ll (leP _ _) (leQ _ _),ll (leQ _ _) (leQ _ _),m.change y,
    d.localAt _ _ _ _ (LeastPredecessor.Internal.weave (same _ _) (y.mono (leQ _ _))) z⟩

theorem clean_presented (e k : N M) (p : TLe P B) (u : Computes (bit P) a) :
    Presented B (clean e P a k) := by
  let G j t V := a (lo j) ≤ t ∧ (k ≤ lo j → ¬overweight e P a (lo j) (hi j) V)
  have r : Stages P G := by
    constructor
    · rintro _ _ _ _ h ⟨l,z⟩
      exact ⟨l,fun i b => z i (over_move (flip (h.mono l)) b)⟩
    · rintro _ _ _ b _ ⟨l,z⟩
      exact ⟨ll l b,z⟩
    exact (Check.le (u.ap ident.left.left) ident.right.left).both
      (impliesPC (Check.le (kon k) ident.left.left)
        (Check.lt (shiftPC (kon 1) ident.left.right)
          (shiftPC (CohenInternal.trialCount e (Digits.fixed (TLe.refl _))
            (Digits.word ident.right.right) (u.ap ident.left.left) ident.left.right)
            ident.left.left)).neg)
  refine ⟨G,raiseStages p r,fun V => ?_⟩
  constructor
  · intro h n l t
    obtain ⟨_,_,q⟩ := h (cp n t)
    simpa only [lo_cp,hi_cp] using q (by simpa only [lo_cp] using l)
  exact fun z j => ⟨_,refl _,fun b => z _ b _⟩
end Edge
