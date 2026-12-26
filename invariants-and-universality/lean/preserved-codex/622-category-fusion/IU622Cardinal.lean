import IU622Perfect
open IU16410 IU823FO Classical
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
universe u
namespace IU622F
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k l r : Γ → N M} {f g : Γ → M.obj}

theorem cantor_perfect {C : M.obj} (hc : CantorDomain M C) : Perfect M C C := by
  let r : Real M := tape (fun _ => 0)
  exact ⟨fun _ h => h,⟨_,(hc _).mpr (cantor_ok r)⟩,fun _ h _ => h,
    fun _ h n => neighbor hc h n⟩

/-- One pair P,K and one pair of actual restrictions D_P,D_K, with the
maps in each family still indexed by their own internal ordinal. -/
theorem same_restrictions (H : IU622.Data (native M) .hc)
    (L : IU622.Data (native M) .tagged) (rows : L.κ = H.κ) (rels : L.E = H.E)
    (ad : AD M) (ord : OrderedUnions M H.C) :
    ∃ P K S' T, Perfect M H.C P ∧ Perfect M H.C K ∧
      Omission H P K S' T ∧ Omission L P K S' T := by
  have same : L.C = H.C := M.ext _ _ (fun x => (L.cantor x).trans (H.cantor x).symm)
  obtain ⟨P,K,A,B,A',B',p,q⟩ := joint_common_omission H L same ad ord
  have e {U V R : M.obj} (r : IU622.Restriction (native M) H.E H.C H.κ R U)
      (s : IU622.Restriction (native M) L.E L.C L.κ R V) : U = V := by
    rw [rows,rels,same] at s
    exact M.ext _ _ (fun d => (r d).trans (s d).symm)
  have a := e p.2.2.2.2.2.1 q.2.2.2.2.2.1
  have b := e p.2.2.2.2.2.2.1 q.2.2.2.2.2.2.1
  subst A'; subst B'
  exact ⟨P,K,A,B,copy_perfect H.cantor p.1,copy_perfect H.cantor p.2.1,p,q⟩

def TagMap (M : Model.{u}) (f A B : M.obj) :=
  (native M).Map f A B ∧ (native M).InjOn f A ∧ (native M).Onto f A B ∧
    ∀ α X, M.mem (M.ordered α X) A → ∃ y, read M f (M.ordered α X) = M.ordered α y

/-- Cancellation of the two concrete graphs, using separation on the
product bound. This uses neither choice nor uniform choices of maps. -/
theorem cancel_graphs {U A B f g : M.obj} (a : TagMap M f A U) (b : TagMap M g B U)
    (pairs : ∀ z, M.mem z B → ∃ α Y, z = M.ordered α Y) :
    ∃ h, TagMap M h A B := by
  let p := fun t => ∃ x y, M.mem x A ∧ M.mem y B ∧
    t = M.ordered x y ∧ read M f x = read M g y
  have d : D (base M) p := by unfold p; fo
  obtain ⟨h,r⟩ := sep (IU622.box (native M) A B) d
  have ep : ∀ x y, M.atPair h x y ↔ M.mem x A ∧ M.mem y B ∧ read M f x = read M g y := by
    intro x y
    constructor
    · intro t
      obtain ⟨_,x',y',u,v,e,k⟩ := (r _).mp t
      obtain ⟨rfl,rfl⟩ := op_inj e
      exact ⟨u,v,k⟩
    · rintro ⟨u,v,k⟩
      exact (r _).mpr ⟨IU622.box_mem (zf M) u v,x,y,u,v,rfl,k⟩
  have map : (native M).Map h A B := by
    apply (IU622.graph_iff (zf M) _ _ _).mp
    constructor
    · intro t ht
      obtain ⟨_,x,y,u,_,e,_⟩ := (r _).mp ht
      exact ⟨x,y,u,e⟩
    · intro x hx
      obtain ⟨y,hy,eq⟩ := b.2.2.1 _ (a.1.2 _ hx).1
      refine ⟨y,hy,(ep x y).mpr ⟨hx,hy,eq.symm⟩,?_⟩
      intro z hz
      obtain ⟨_,v,e⟩ := (ep x z).mp hz
      exact b.2.1 _ _ v hy (e.symm.trans eq.symm)
  have eq (x : M.obj) (hx : M.mem x A) : read M f x = read M g (read M h x) :=
    ((ep x _).mp (map.2 _ hx).2).2.2
  refine ⟨h,map,?_,?_,?_⟩
  · intro x y hx hy e
    change read M h x = read M h y at e
    exact a.2.1 _ _ hx hy ((eq x hx).trans ((congrArg (read M g) e).trans (eq y hy).symm))
  · intro y hy
    obtain ⟨x,hx,e⟩ := a.2.2.1 _ (b.1.2 _ hy).1
    exact ⟨x,hx,(IU622.value (zf M) map ((ep _ _).mpr ⟨hx,hy,e⟩)).2.symm⟩
  · intro α X hx
    obtain ⟨β,Y,e⟩ := pairs _ (map.2 _ hx).1
    change read M h (M.ordered α X) = M.ordered β Y at e
    have v : M.mem (M.ordered β Y) B := e ▸ (map.2 _ hx).1
    obtain ⟨x,u⟩ := a.2.2.2 _ _ hx
    obtain ⟨y,w⟩ := b.2.2.2 _ _ v
    have q := eq _ hx
    rw [u,e,w] at q
    exact ⟨Y,by rw [e,(op_inj q).1]⟩

/-- A pointwise §6.2.1(iv) witness, with the target set and the map
both elements of the same model. -/
def ToProduct (M : Model.{u}) (κ C A : M.obj) :=
  ∃ U f, (∀ z, M.mem z U ↔ ∃ α x, M.mem α κ ∧ M.mem x C ∧ z = M.ordered α x) ∧
    TagMap M f A U

theorem from_product {u : IU622.Mode} (L : IU622.Data (native M) u) {A : M.obj}
    (a : ToProduct M L.κ L.C A) (b : ToProduct M L.κ L.C L.D) :
    ∃ h, TagMap M h A L.D := by
  obtain ⟨U,f,e,v⟩ := a
  obtain ⟨V,g,q,w⟩ := b
  have z : U = V := M.ext U V (fun x => (e x).trans (q x).symm)
  subst V
  apply cancel_graphs v w
  intro d hd
  obtain ⟨α,_,Y,_,_,_,k⟩ := (L.tagged _).mp hd
  exact ⟨α,Y,k⟩

theorem cardinal_transfer {u : IU622.Mode} (L : IU622.Data (native M) u)
    {A B : M.obj} (d : ToProduct M L.κ L.C L.D)
    (p : ToProduct M L.κ L.C A)
    (k : L.κ ≠ M.empty → ToProduct M L.κ L.C B) :
    (native M).Equinum A L.D ∧ (L.κ ≠ M.empty → (native M).Equinum B L.D) := by
  obtain ⟨f,m,i,o,_⟩ := from_product L p d
  refine ⟨⟨f,m,i,o⟩,?_⟩
  intro pos
  obtain ⟨g,h,j,v,_⟩ := from_product L (k pos) d
  exact ⟨g,h,j,v⟩

end IU622F
