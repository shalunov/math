import B2NodeEdges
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

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}

def wordAt (V : ZFCModel.{0}) (γ T n w : V.obj) :=
  V.mem n V.omega ∧ V.mem w (V.app T n) ∧ V.Map w n γ

def treePass (V : ZFCModel.{0}) (γ T : V.obj) :=
  ∃ f, V.Map f V.omega γ ∧ ∀ i, V.mem i V.omega → ∃ w, wordAt V γ T i w ∧ V.sub w f

def levelTree (V : ZFCModel.{0}) (γ T : V.obj) :=
  (∀ n, V.mem n V.omega → ∀ w, V.mem w (V.app T n) → V.Map w n γ) ∧
  (∀ n w, wordAt V γ T n w → ∀ i, V.mem i n → ∃ v, V.mem v (V.app T i) ∧ V.sub v w)

theorem word_union (words : ∀ w, V.mem w Y → ∃ n, wordAt V γ T n w)
    (chain : ∀ w v, V.mem w Y → V.mem v Y → V.sub w v ∨ V.sub v w)
    (long : ∀ i, V.mem i V.omega → ∃ n w, V.mem w Y ∧ wordAt V γ T n w ∧ V.mem i n) :
    V.Map (V.sUnion Y) V.omega γ := by
  obtain ⟨R,r⟩ := V.relate V.omega γ (V.env Y)
    (fun s => ∃ w, V.mem w (s 2) ∧ V.atPair w (s 0) (s 1)) (by sets16410)
  have total : ∀ i, V.mem i V.omega → ∃ y, V.mem y γ ∧ ∃ w, V.mem w Y ∧ V.atPair w i y := by
    intro i h
    obtain ⟨n,w,p,⟨_,_,m⟩,j⟩ := long i h
    exact ⟨_,(m.2 _ j).1,w,p,(m.2 _ j).2⟩
  obtain ⟨f,m,d⟩ := select r total
  have e : V.sUnion Y = f := by
    refine V.laws.ext _ _ (fun z => (V.laws.union_spec _ z).trans ⟨?_,?_⟩)
    · rintro ⟨w,l,s⟩
      obtain ⟨n,t,_,g⟩ := words w l
      obtain ⟨i,h,rfl⟩ := g.1 _ s
      have k := V.omega_ord.1 _ t _ h
      obtain ⟨v,o,b⟩ := d _ k
      have q : V.app w i = V.app f i := by
        rcases chain _ _ l o with u|u
        · obtain ⟨_,_,_,a⟩ := words _ o
          exact (map_at a (u _ s)).symm.trans (map_at a b)
        exact map_at g (u _ b)
      rw [q]
      exact (m.2 _ k).2
    intro h
    obtain ⟨i,k,rfl⟩ := m.1 _ h
    exact d i k
  exact e.symm ▸ m

theorem levelTree.projection (t : levelTree V γ T)
    (words : ∀ w, V.mem w Y → ∃ n, wordAt V γ T n w)
    (chain : ∀ w v, V.mem w Y → V.mem v Y → V.sub w v ∨ V.sub v w)
    (long : ∀ i, V.mem i V.omega → ∃ n w, V.mem w Y ∧ wordAt V γ T n w ∧ V.mem i n) :
    treePass V γ T := by
  refine ⟨_,word_union words chain long,?_⟩
  intro i h
  obtain ⟨n,w,l,s,k⟩ := long _ h
  obtain ⟨v,m,u⟩ := t.2 n w s i k
  exact ⟨v,⟨h,m,t.1 _ h _ m⟩,fun z j => (V.laws.union_spec _ _).mpr ⟨w,l,u z j⟩⟩


end IU13B2.Dyadic.InternalTree.Loom
