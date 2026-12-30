import B2MarkedBounds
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

theorem columnBody.bind (G : SharpEMDecoder V) {d : V.obj} (dc : V.mem d G.C) :
    ∃ c, V.mem c G.C ∧ ∀ {A U C E S a}, sharpEMTicketFrame V A U C E S →
      V.isTrans U → V.mem A U → V.Map a V.omega U →
      (V.atPair S c a ↔ sharpEMInst V U S d a A) := by
  obtain ⟨L,n,e,r,i,p,il,body⟩ := columnBody.retain G dc
  obtain ⟨H,m,F,R,j,k,q,w,jh,kh,sub,sup⟩ := columnBody.guard_rows p
  obtain ⟨_,_,p₁,k₁,b₁⟩ := q.addImp kh (w.sub _ il)
  obtain ⟨_,_,p₂,k₂,b₂⟩ := p₁.addImp (k₁.sub _ jh) (selfSucc _ _)
  obtain ⟨_,_,p₃,k₃,b₃⟩ := p₂.addAll (selfSucc _ _)
  have l := k₂.trans k₃
  have t := k₁.trans l
  refine ⟨_,p₃.code p₂.bound,?_⟩
  intro A U C E S a fr tr au am
  rw [p₃.forallAt b₃ fr am]
  have test (b) (bm : V.Map b V.omega U) :
      V.atPair S (root V _ _ (V.succ m)) b ↔
        (columnSubset V A U b → columnSuperset V A U b → V.atPair S d b) :=
    (p₃.imp p₁.bound (q.index jh) q.bound (k₃.row (selfSucc _ _) b₂) fr bm).trans
      (imp_congr (sub p₃ t fr bm)
        ((p₃.imp q.bound (q.index kh) (p.index il) (l.row (selfSucc _ _) b₁) fr bm).trans
          (imp_congr (sup p₃ t fr bm) (body p₃ (w.trans t) fr bm))))
  constructor
  · intro hit
    obtain ⟨b,bm,pb⟩ := sharp_assignment_push_exists au am
    have eq := (columnBounds_iff tr au bm).mpr (map_at bm pb.1)
    exact ⟨b,bm,pb,(test _ bm).mp (hit _ au b bm pb) eq.1 eq.2⟩
  rintro ⟨z,zm,pz,zt⟩ y _ b bm pb
  apply (test b bm).mpr
  intro l h
  have eq := (map_at bm pb.1).symm.trans ((columnBounds_iff tr au bm).mp ⟨l,h⟩)
  exact sharp_assignment_push_unique am zm bm pz (eq ▸ pb) ▸ zt

end IU13B2.Dyadic.InternalTree.Loom
