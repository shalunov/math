import IU622Labels
open IU16410 IU823FO Classical IU622F
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
universe u
namespace IU622Join
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k l r : Γ → N M} {f g : Γ → M.obj}

variable {mode : IU622.Mode}

theorem select_split (ad : AD M) (H : IU622.Data (native M) .hc)
    (L : IU622.Data (native M) .tagged) :
    ∃ P K W, AvoidanceCode H W ∧ AvoidanceCode L W ∧ GoodSplit M H.C W P K ∧
      UniqueRows H P ∧ UniqueRows H K ∧
      ∀ i x y, M.mem i H.κ → M.mem x P → M.mem y K → ¬ M.atPair (read M H.E i) x y := by
  obtain ⟨W,a,b,r⟩ := triple_table ad H L
  obtain ⟨B,c,g⟩ := mycielski (M:=M) (C:=H.C) H.cantor a.1
  have u := unique_on_generic g (copy_perfect H.cantor c).1 r
  obtain ⟨P,K,p,k,hp,hk,pb,kb,dis⟩ := IU622.split_copy (zf M) H.cantor c
  refine ⟨P,K,W,a,b,⟨p,k,hp,hk,dis,?_⟩,?_,?_,?_⟩
  · intro m j x y hx inj hy
    apply outside_range (m:=m) g (IU622.enlarge hx pb) inj (kb _ hy) _ j
    intro i hi t
    exact dis _ hy (t ▸ (show M.mem (read M x i) P from (hx.2 _ hi).1))
  · exact fun i x y hi hx hy => u i x y hi (pb x hx) (pb y hy)
  · exact fun i x y hi hx hy => u i x y hi (kb x hx) (kb y hy)
  · intro i x y hi hx hy e
    have a := u i x y hi (pb x hx) (kb y hy) e
    exact dis _ hy (a ▸ hx)

def Labelled (L : IU622.Data (native M) mode) (P D' U : M.obj) :=
  ∃ b f, IU622.Embeds (native M) b L.C ∧ IU622.Image (native M) b L.C P ∧
    TagMap M f D' U ∧ ∀ i x, M.mem i L.κ → M.mem x L.C →
      M.atPair f (named L b i x) (M.ordered i x)

theorem labels_of_split (L : IU622.Data (native M) mode) {P D' U : M.obj}
    (q : ProductSet M L.κ L.C U) (p : IU622.CantorCopy (native M) L.C P)
    (r : IU622.Restriction (native M) L.E L.C L.κ P D') (u : UniqueRows L P) :
    Labelled L P D' U := by
  obtain ⟨b,e,im⟩ := p
  obtain ⟨f,t,h⟩ := label_graph L u e im r q
  exact ⟨b,f,e,im,t,h⟩

theorem has_product {L : IU622.Data (native M) mode} {P D' U : M.obj}
    (q : ProductSet M L.κ L.C U) (h : Labelled L P D' U) : ToProduct M L.κ L.C D' := by
  obtain ⟨_,f,_,_,t,_⟩ := h
  exact ⟨U,f,q,t⟩

theorem restriction_sub (L : IU622.Data (native M) mode) {P D' : M.obj} (hp : M.sub P L.C)
    (r : IU622.Restriction (native M) L.E L.C L.κ P D') : M.sub D' L.D := by
  intro d hd
  obtain ⟨i,x,B,hi,hx,c,e⟩ := (r _).mp hd
  exact (L.tagged _).mpr ⟨i,x,B,hi,hp _ hx,c,e⟩

def Both (H : IU622.Data (native M) .hc) (L : IU622.Data (native M) .tagged)
    (P K A B U : M.obj) :=
  Perfect M H.C P ∧ Perfect M H.C K ∧ Omission H P K A B ∧ Omission L P K A B ∧
  ProductSet M H.κ H.C U ∧ Labelled H P A U ∧ Labelled H K B U ∧
  (∀ i x y, M.mem i H.κ → M.mem x P → M.mem y K → ¬ M.atPair (read M H.E i) x y)

theorem labelled_omission (H : IU622.Data (native M) .hc)
    (L : IU622.Data (native M) .tagged) (rows : L.κ = H.κ) (rels : L.E = H.E)
    (ad : AD M) : ∃ P K A B U, Both H L P K A B U := by
  obtain ⟨P,K,W,a,b,s,u,v,d⟩ := select_split ad H L
  have same : L.C = H.C := M.ext _ _ (fun x => (L.cantor x).trans (H.cantor x).symm)
  have s' : GoodSplit M L.C W P K := by rw [same]; exact s
  obtain ⟨A,B,h⟩ := read_split H a s
  obtain ⟨A',B',g⟩ := read_split L b s'
  have e {Y Z R : M.obj} (p : IU622.Restriction (native M) H.E H.C H.κ R Y)
      (q : IU622.Restriction (native M) L.E L.C L.κ R Z) : Y = Z := by
    rw [rows,rels,same] at q
    exact M.ext _ _ (fun t => (p t).trans (q t).symm)
  have aa := e h.2.2.2.2.2.1 g.2.2.2.2.2.1
  have bb := e h.2.2.2.2.2.2.1 g.2.2.2.2.2.2.1
  subst A'; subst B'
  obtain ⟨U,q⟩ := product_exists M H.κ H.C
  exact ⟨P,K,A,B,U,copy_perfect H.cantor h.1,copy_perfect H.cantor h.2.1,h,g,q,
    labels_of_split H q h.1 h.2.2.2.2.2.1 u,labels_of_split H q h.2.1 h.2.2.2.2.2.2.1 v,d⟩

end IU622Join
