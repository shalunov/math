import BitReadback1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Canonical
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J L Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}

def request (n P ord h arg : S.{u}) :=
  pairSet (pairSet n P) (pairSet ord (pairSet h arg))

variable (H : Hosts V) (C : Coding V O K Rl) (N : Clock O)

def OnOrder (n P ord h arg y : S.{u}) :=
  OrderGraph n P ord ∧ SetFunction n K arg ∧ RawOutput H C N n P ord h arg y

def Answer (z y : S.{u}) :=
  ∃ n ∈ V, ∃ P ∈ V, ∃ ord ∈ V, ∃ h ∈ V, ∃ arg ∈ V,
    z.Equiv (request n P ord h arg) ∧ OnOrder H C N n P ord h arg y

theorem onOrderD {n P ord h t : A → S.{u}}
    (hn : T c R n) (hp : T c R P) (hf : T c R ord) (hh : T c R h)
    (ht : T c R t) (hy : T c R y) :
    D c R (fun r => OnOrder H C N (n r) (P r) (ord r) (h r) (t r) (y r)) :=
  (orderD hn hp hf).and ((functionD hn (con c C.kappa) ht).and
    (rawOutputD H C N hn hp hf hh ht hy))

theorem answerD (c : Frame V m) : Relation c (Answer H C N) := by
  intro A R x y tx ty
  exact ((tx.wk.wk.wk.wk.wk.eq
    (((var c).wk.wk.wk.wk.pair (var c).wk.wk.wk).pair
      ((var c).wk.wk.pair ((var c).wk.pair (var c))))).and
        (onOrderD H C N (var c).wk.wk.wk.wk (var c).wk.wk.wk (var c).wk.wk (var c).wk
          (var c) ty.wk.wk.wk.wk.wk)).existsV.existsV.existsV.existsV.existsV

theorem answerIff (c : Frame V m) {n P ord h arg y : S.{u}} (hn : n ∈ V) (hp : P ∈ V)
    (ho : ord ∈ V) (hh : h ∈ V) (ha : arg ∈ V) (hy : y ∈ V) :
    Answer H C N (request n P ord h arg) y ↔ OnOrder H C N n P ord h arg y := by
  refine ⟨?_,fun r => ⟨_,hn,_,hp,_,ho,_,hh,_,ha,.refl _,r⟩⟩
  rintro ⟨n',hn',P',hp',o',ho',h',hh',a',_,e,r⟩
  obtain ⟨l,b⟩ := groundPair_inj e
  obtain ⟨en,ep⟩ := groundPair_inj l
  obtain ⟨eo,t⟩ := groundPair_inj b
  obtain ⟨eh,ea⟩ := groundPair_inj t
  have d : Relation c (fun i j => OnOrder H C N i j ord h arg y) :=
    fun i j => onOrderD H C N i j (con c ho) (con c hh) (con c ha) (con c hy)
  have f : Relation c (fun i j => OnOrder H C N n' P' i j arg y) :=
    fun i j => onOrderD H C N (con c hn') (con c hp') i j (con c ha) (con c hy)
  have g : Relation c (OnOrder H C N n' P' o' h') :=
    fun i j => onOrderD H C N (con c hn') (con c hp') (con c ho') (con c hh') i j
  exact (d.congr hn hp en ep).mpr ((f.congr ho hh eo eh).mpr
    ((g.congr ha hy ea (.refl y)).mpr r))

end IU1795.Ordinary.Canonical
end
