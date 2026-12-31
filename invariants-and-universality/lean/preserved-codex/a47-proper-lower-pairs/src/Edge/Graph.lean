import Edge.Append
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
variable {φ ψ χ : Real M → Real M}

def functional (Y : Real M) :=
  ∀ n i j, bit Y (cp n i) = 1 → bit Y (cp n j) = 1 → i = j

theorem functional_presented (B : Real M) : Presented B functional := by
  let I (z : N M) := cp (lo z) (lo (hi z))
  let J (z : N M) := cp (lo z) (hi (hi z))
  let D j t Y := I j < t ∧ J j < t ∧ (bit Y (I j) = 1 → bit Y (J j) = 1 → lo (hi j) = hi (hi j))
  have r : Stages B D := by
    constructor
    · rintro j t X Y h ⟨l,m,b⟩
      exact ⟨l,m,fun p q => b ((h _ l).trans p) ((h _ m).trans q)⟩
    · rintro j t s h X ⟨l,m,b⟩
      exact ⟨tll l h,tll m h,b⟩
    have a : Computes (bit B) (fun i => I (lo i)) := ident.left.left.pair ident.left.right.left
    have b : Computes (bit B) (fun i => J (lo i)) := ident.left.left.pair ident.left.right.right
    exact (Check.lt a ident.right.left).both ((Check.lt b ident.right.left).both
      (impliesPC (Check.eq (samplePC ident.right.right a) (kon 1))
        (impliesPC (Check.eq (samplePC ident.right.right b) (kon 1))
          (Check.eq ident.left.right.left ident.left.right.right))))
  refine ⟨D,r,fun Y => ?_⟩
  constructor
  · intro a n i j
    obtain ⟨_,_,_,b⟩ := a (cp n (cp i j))
    simpa only [I,J,lo_cp,hi_cp] using b
  exact fun a z => ⟨plus (S (I z)) (S (J z)),tll (next _) (leP _ _),tll (next _) (leQ _ _),
    a _ _ _⟩

def witnesses (m : N M) (H U V : Real M) :=
  ∀ n, ∃ a b c, a < m ∧ b < m ∧ c < m ∧
    bit U (cp n a) = 1 ∧ bit V (cp n b) = 1 ∧ bit H (cp n c) = 1 ∧
    (plus b c = a ∨ plus b c = plus a m)

theorem graph_iff : Difference m G U V ↔
    functional U ∧ functional V ∧ functional G ∧ witnesses m G U V := by
  have one {X : Real M} (p : ∀ n, ∃ a, At X n a) : functional X := by
    intro n i j a b
    obtain ⟨k,c⟩ := p n
    exact ((c i).mp a).trans ((c j).mp b).symm
  have atBit {X : Real M} (p : functional X) {n a} (r : bit X (cp n a) = 1) : At X n a :=
    fun _ => ⟨fun g => p _ _ _ g r,fun e => e.symm ▸ r⟩
  constructor
  · intro h
    refine ⟨one (fun n => ?_),one (fun n => ?_),one (fun n => ?_),fun n => ?_⟩
    · obtain ⟨_,_,_,_,_,_,a,_⟩ := h n
      exact ⟨_,a⟩
    · obtain ⟨_,_,_,_,_,_,_,b,_⟩ := h n
      exact ⟨_,b⟩
    · obtain ⟨_,_,_,_,_,_,_,_,c,_⟩ := h n
      exact ⟨_,c⟩
    obtain ⟨a,b,c,g,l,v,s,u,w,d⟩ := h n
    exact ⟨a,b,c,g,l,v,(s a).mpr rfl,(u b).mpr rfl,(w c).mpr rfl,d⟩
  rintro ⟨u,v,g,w⟩ n
  obtain ⟨a,b,c,r,q,h,i,j,k,l⟩ := w n
  exact ⟨a,b,c,r,q,h,atBit u i,atBit v j,atBit g k,l⟩

def seenAt (φ : Real M → Real M) (μ : Fn M) (n v t : N M) (Y : Real M) :=
  μ (S (cp n v)) ≤ t ∧ bit (φ Y) (cp n v) = 1

theorem seenPC {μ : Fn M} (d : Scan B φ) (l : Computes (bit B) μ)
    (i : Computes (bit B) a) (j : Computes (bit B) b)
    (t : Computes (bit B) c) (v : Computes (bit B) f) :
    Check (bit B) (fun z => seenAt φ μ (a z) (b z) (c z) (sample (f z))) :=
  (Check.le (l.ap (i.pair j).succ) t).both
    (Check.eq ((d.1 (Digits.word v)).get ident (i.pair j)) (kon 1))

theorem seenLater {μ : Fn M} (u : t ≤ s) (h : seenAt φ μ i j t V) :
    seenAt φ μ i j s V := ⟨ll h.1 u,h.2⟩

theorem seenMove {μ : Fn M} (u : ∀ X Y n, Agree X Y (μ n) → Agree (φ X) (φ Y) n)
    (r : Agree X Y t) (h : seenAt φ μ i j t X) : seenAt φ μ i j t Y :=
  ⟨h.1,(u X Y _ (r.mono h.1) _ (next _)).symm.trans h.2⟩

theorem equationPC (i : Computes o a) (j : Computes o b) (l : Computes o c) (m : N M) :
    Check o (fun z => plus (b z) (c z) = a z ∨ plus (b z) (c z) = plus (a z) m) := by
  apply (impliesPC (Check.eq (j.add l) i).neg (Check.eq (j.add l) (i.add (kon m)))).congr
  intro z
  exact or_iff_not_imp_left.symm

theorem witnesses_presented (m : N M) (a : Scan B φ) (b : Scan B ψ) (c : Scan B χ) :
    Presented B (fun Y => witnesses m (χ Y) (φ Y) (ψ Y)) := by
  obtain ⟨μ,p,u⟩ := a.2
  obtain ⟨ν,q,v⟩ := b.2
  obtain ⟨τ,r,w⟩ := c.2
  let L n t Y i j k :=
    i < m ∧ j < m ∧ k < m ∧ seenAt φ μ n i t Y ∧ seenAt ψ ν n j t Y ∧
    seenAt χ τ n k t Y ∧ (plus j k = i ∨ plus j k = plus i m)
  let D n t Y := ∃ z, z < t ∧ L n t Y (lo z) (lo (hi z)) (hi (hi z))
  have d : Stages B D := by
    constructor
    · rintro n t X Y h ⟨z,o,i,j,k,e,f,g,l⟩
      exact ⟨z,o,i,j,k,seenMove u h e,seenMove v h f,seenMove w h g,l⟩
    · rintro n t s h X ⟨z,o,i,j,k,e,f,g,l⟩
      exact ⟨z,tll o h,i,j,k,seenLater h e,seenLater h f,seenLater h g,l⟩
    unfold D
    apply checkSome _ ident.right.left
    let x := (ident (o:=bit B)).right.left
    let y := (ident (o:=bit B)).right.right.left
    let z := (ident (o:=bit B)).right.right.right
    exact (Check.lt x (kon m)).both ((Check.lt y (kon m)).both ((Check.lt z (kon m)).both
      ((seenPC a p ident.left.left x ident.left.right.left ident.left.right.right).both
      ((seenPC b q ident.left.left y ident.left.right.left ident.left.right.right).both
      ((seenPC c r ident.left.left z ident.left.right.left ident.left.right.right).both
      (equationPC x y z m))))))
  refine ⟨D,d,fun Y => ?_⟩
  constructor
  · intro h n
    obtain ⟨_,z,_,i,j,k,e,f,g,l⟩ := h n
    exact ⟨_,_,_,i,j,k,e.2,f.2,g.2,l⟩
  intro h n
  obtain ⟨i,j,k,x,y,z,e,f,g,l⟩ := h n
  let A := μ (S (cp n i))
  let C := ν (S (cp n j))
  let E := τ (S (cp n k))
  let t := plus (S (cp i (cp j k))) (plus A (plus C E))
  refine ⟨t,cp i (cp j k),tll (next _) (leP _ _),?_⟩
  simp only [lo_cp,hi_cp]
  exact ⟨x,y,z,⟨ll (leP _ _) (leQ _ _),e⟩,⟨ll (ll (leP _ _) (leQ _ _)) (leQ _ _),f⟩,
    ⟨ll (ll (leQ _ _) (leQ _ _)) (leQ _ _),g⟩,l⟩

theorem difference_presented (m : N M) (a : Scan B φ) (b : Scan B ψ) (c : Scan B χ) :
    Presented B (fun Y => Difference m (χ Y) (φ Y) (ψ Y)) :=
  (((functional_presented B).pre a).both (((functional_presented B).pre b).both
    (((functional_presented B).pre c).both (witnesses_presented m a b c)))).of_eq
      (fun _ => graph_iff.symm)
end Edge
