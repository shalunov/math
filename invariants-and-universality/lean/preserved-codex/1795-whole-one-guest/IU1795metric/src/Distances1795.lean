import MassGraph1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Fourth
open IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}
variable {W U₀ P₀ A₀ D₀ E₀ I₀ s d a b f v w r t n i g j h bank : S.{u}}
open InvariantsUniversality.Omission
open scoped BigOperators

variable (L : Rules c W N)
variable {F : Type} [AddCommGroup F] [DecidableEq F] {k : ℕ} {p : Fin k → ℕ × ℕ}
  {u₀ : Site W →₀ F} {l : Finset (Site W)}
open IU179.Packing
variable [Fintype F] [One F] {Q Z δ : S.{u}} {x₀ y₀ z₀ : Site W →₀ F}

abbrev Space (V W : S.{u}) (N : Clock O) (F : Type) [Fintype F] [AddCommGroup F]
    [One F] (U₀ E₀ P₀ A₀ D₀ I₀ : S.{u}) :=
  CodeSpace V W N F U₀ E₀ P₀ A₀ D₀ I₀

variable (q : Space V W N F U₀ E₀ P₀ A₀ D₀ I₀)

omit [DecidableEq F] [One F] in
theorem applyRead {op : F → F → F} (p : Pointwise N W op a b d)
    (x : Reads N a x₀) (y : Reads N b y₀) (z : Site W →₀ F)
    (e : ∀ i, z i = op (x₀ i) (y₀ i)) : Reads N d z :=
  fun i => (p _ (repMem i) _).mpr ⟨_,_,x i,y i,(e i).symm⟩

omit [DecidableEq F] [One F] in
theorem readEq (down : ∀ n ∈ O, Normalize.sub n O) (p : Vector V W N F a)
    (r : Vector V W N F b) (x : Reads N a x₀) (y : Reads N b y₀) :
    a.Equiv b ↔ x₀ = y₀ := by
  constructor
  · intro e
    ext i
    exact (r.atKey down (rep i)).unique
      (by simpa only [Value,PSet.Mem.congr_right e] using x i) (y i)
  intro h
  subst y₀
  have u (a b : S.{u}) (p : Vector V W N F a) (x : Reads N a x₀) (y : Reads N b x₀)
      (z) (hz : z ∈ W) (i : F) (hi : Value N a z i) : Value N b z i := by
    have e := (p.atKey down z).unique hi ((atRep hz _).mp (x _))
    exact e.symm ▸ (atRep hz _).mp (y _)
  apply PSet.Mem.ext
  exact fun i => ⟨p.sub down r (u _ _ p x y) i,r.sub down p (u _ _ r y x) i⟩

structure Distance (L : Rules c W N) (F : Type) [Fintype F] [AddCommGroup F] [DecidableEq F]
    (U₀ P₀ Z δ : S.{u}) : Prop where
  values : Z ∈ V
  graph : δ ∈ V
  fn : SetFunction P₀ Z δ
  read : ∀ a ∈ U₀, ∀ b ∈ U₀, ∀ t, pairSet (pairSet a b) t ∈ δ →
    ∀ x y : Site W →₀ F, Reads N a x → Reads N b y → Strict N t (mass L (x - y))
  cuts : ∀ a b t, pairSet (pairSet a b) t ∈ δ → Cut N t

include q in
theorem distanceGraph (prices : Prices V N Q) :
    ∃ Z δ, Distance L F U₀ P₀ Z δ := by
  obtain ⟨hu,space,_,_,_,_,_,hp,sq,_,_,hd,diff,_⟩ := q
  have ok (v) (hv : v ∈ U₀) := ((space v).mp hv).2
  obtain ⟨Z,hz,g,hg,fn,p⟩ := massGraph L prices hu ok
  obtain ⟨δ,hδ,s,u⟩ := chain c hp hu hz hd diff.1 hg fn
  have read (a) (ha : a ∈ U₀) (b) (hb : b ∈ U₀) (t)
      (e : pairSet (pairSet a b) t ∈ δ) (x y : Site W →₀ F)
      (rx : Reads N a x) (ry : Reads N b y) : Strict N t (mass L (x-y)) := by
    have ab := (prodPair sq).mpr ⟨ha,hb⟩
    obtain ⟨d,h,dif⟩ := (diff.1.2 _ ab).1
    have point := (onPair (W := W) N (fun x y : F => x - y) ha hb).mp
      ((diff.2 _ ab _ h).mp dif)
    obtain ⟨t',_,f⟩ := (fn.2 _ h).1
    have eq := unique s e (u _ _ _ dif f)
    exact p d t ((PSet.Mem.congr_left (pairSet_congr (.refl _) eq)).mpr f) (x-y)
      (applyRead point rx ry (x-y) (fun _ => rfl))
  refine ⟨Z,δ,hz,hδ,s,read,fun a b t e => ?_⟩
  obtain ⟨ha,hb⟩ := (prodPair sq).mp (typed s e).1
  obtain ⟨x,rx⟩ := readSparse L.down (ok _ ha)
  obtain ⟨y,ry⟩ := readSparse L.down (ok _ hb)
  exact (read _ ha _ hb _ e x y rx ry).cut (mass_nonneg L _)

end IU1795.Ordinary.Fourth
end
