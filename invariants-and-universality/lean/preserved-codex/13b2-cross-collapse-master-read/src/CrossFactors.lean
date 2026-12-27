import CrossFactorDense
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.Cross
variable {M V : ZFCModel.{0}}

open FixLabels StemCode
variable {G : Set M.obj} {H : Set V.obj} {s J t K L a q N D : M.obj} {A : Stock M}

variable {Z : Set M.obj} {p b x y : M.obj}

variable (z : Generic (tripleOrder A) Z)

theorem factor_second : Generic (successor A (factor_first z)) (secondFilter z) := by
  obtain ⟨N,h⟩ := edge_name A
  let g := factor_first z
  let B := secondPresentation A h g
  let e := emb g
  apply meets_generic B
  refine ⟨?_,?_,?_,?_,fun _ d => factor_dense z B d⟩
  · rintro _ ⟨p,a,m,rfl⟩
    exact (e.mem _ _).mpr (triple_simple.mp (z.valid _ m)).2.1
  · obtain ⟨x,hx⟩ := z.nonempty
    obtain ⟨p,a,_,_,_,rfl⟩ := z.valid _ hx
    exact ⟨_,p,a,hx,rfl⟩
  · rintro _ y ⟨p,a,m,rfl⟩ hy j
    obtain ⟨b,hb,rfl⟩ := (e.members A.Q _).mp hy
    obtain ⟨u,hu,k⟩ := on_hand g hb
    obtain ⟨r,f,_⟩ := factor_upper z m hb ((B.edge _ _).mp j).2.2 hu (triple_simple.mp k).2.2
    exact ⟨r,b,f,rfl⟩
  · rintro _ _ ⟨p,a,m,rfl⟩ ⟨q,b,n,rfl⟩
    obtain ⟨x,hx,k,l⟩ := z.directed _ m _ n
    obtain ⟨r,t,_,_,_,rfl⟩ := z.valid _ hx
    exact ⟨_,⟨r,t,hx,rfl⟩,(B.edge _ _).mpr (second_of_step z hx k),
      (B.edge _ _).mpr (second_of_step z hx l)⟩

theorem master_triples {U : V.obj} (c : Copy M V U) (w : WellFounded V.mem)
    (B : Stock V) (name : EdgeName A N) (start : Triple A x) :
    let e := c.inclusion
    ∃ m, IU11121.Forcing.Refines (tripleOrder B) m (e.j x) ∧
      ∃ (G : Set M.obj) (g : Generic (first M) G), PacketReflection e A B N g →
        ∀ {Z : Set V.obj}, Generic (tripleOrder B) Z → m ∈ Z →
          ∃ Y, Generic (tripleOrder A) Y ∧ x ∈ Y ∧
            ∀ y, Triple A y → (e.j y ∈ Z ↔ y ∈ Y) := by
  intro e
  obtain ⟨p,a,hp,ha,d,rfl⟩ := start
  obtain ⟨f,G,b,_,_,_,r,g,k⟩ := master c w B name (triple_simple.mpr ⟨hp,ha,d⟩)
  refine ⟨_,r,G,g,?_⟩
  intro reflect Z h hz
  obtain ⟨Y,j,l,t⟩ := (k reflect (factor_first h) (projects h hz) (factor_second h)
    ⟨_,_,hz,rfl⟩).2.2
  exact ⟨Y,j,l,fun y hy => by rw [←factor_eq h]; exact t y hy⟩

end IU13B2.Dyadic.Cross
