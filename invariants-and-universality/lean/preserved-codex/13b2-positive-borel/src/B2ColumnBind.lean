import B2ColumnBoundRead
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

open GuardedCode
variable {G : SharpEMDecoder V} {i j n m e r z E : V.obj}
variable {p q : V.obj → V.obj → V.obj → Prop}

theorem columnRead.bind (G : SharpEMDecoder V) (φ : Formula)
    (t : Nat → V.obj) (tw : ∀ j, V.mem (t j) V.omega) :
    ∃ c, V.mem c G.C ∧ ∀ {A U C E S a}, sharpEMTicketFrame V A U C E S →
      V.isTrans U → V.mem A U → V.Map a V.omega U →
      (V.atPair S c a ↔ ∀ b, V.Map b V.omega U → sharpAssignmentPush V a b A →
        sharpClassSat V.mem (fun z => V.mem z U) (fun j => V.app b (t j)) φ) := by
  obtain ⟨L,n,e,r,i,j,p,il,jl,sub,sup⟩ := columnRead.bounds G
  obtain ⟨H,m,f,g,k,c,k₀,kh,read⟩ := p.compile φ t tw
  have ordinary : columnRead G H f k (fun _ U b =>
      sharpClassSat V.mem (fun z => V.mem z U) (fun j => V.app b (t j)) φ) := read
  obtain ⟨_,_,p₁,k₁,u⟩ := columnRead.imp c (k₀.sub _ jl) kh (sup.keep k₀) ordinary
  obtain ⟨_,_,p₂,_,v⟩ := columnRead.imp p₁ ((k₀.trans k₁).sub _ il) (selfSucc _ _)
    (sub.keep (k₀.trans k₁)) u
  obtain ⟨_,_,p₃,_,w⟩ := columnRead.all p₂ (selfSucc _ _) v
  refine ⟨_,p₃.code p₂.bound,?_⟩
  intro A U C E S a fr tr au am
  rw [w p₃ (Keeps.refl _ _ _) fr am]
  constructor
  · intro test b bm pb
    have h := (columnBounds_iff tr au bm).mpr (map_at bm pb.1)
    exact test _ au b bm pb h.1 h.2
  intro test x _ b bm pb l u
  have e := (map_at bm pb.1).symm.trans ((columnBounds_iff tr au bm).mp ⟨l,u⟩)
  exact test b bm (e ▸ pb)

end IU13B2.Dyadic.InternalTree.Loom
