import ExtensionRepresent1636

/-! Change of coordinates for the square decoder. Products, label maps,
the transported decoder, and arbitrary targets are internal graphs. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] (U : Ultra A)

theorem square_map {X Y F : Obj U} (f : Arr F X Y) :
    ∃ G, Arr G (product X X) (product Y Y) ∧
      ∀ x y a b, Edge F x a → Edge F y b → Edge G (opair x y) (opair a b) := by
  obtain ⟨g,rfl⟩ := onto U F
  let Q (z t : Obj U) := ∃ x y a b, z = opair x y ∧ t = opair a b ∧
      Edge (obj U g) x a ∧ Edge (obj U g) y b
  let d (z t : Name A) := ⨆ x, ⨆ y, ⨆ a, ⨆ b, beq z (pair x y) ⊓
    (beq t (pair a b) ⊓ (mem (pair x a) g ⊓ mem (pair y b) g))
  have e (z t : Name A) : Q (obj U z) (obj U t) ↔ U.holds (d z t) := by
    unfold Q d
    refine ex_iff U (Stable.any fun _ => Stable.any fun _ => Stable.any fun _ =>
      (stable_pair_l _ _).and ((Stable.const _).and
        ((stable_edge' _ _).and (Stable.const _)))) fun x => ?_
    refine ex_iff U (Stable.any fun _ => Stable.any fun _ =>
      (stable_pair_r _ _).and ((Stable.const _).and
        ((Stable.const _).and (stable_edge' _ _)))) fun y => ?_
    refine ex_iff U (Stable.any fun _ =>
      (Stable.const _).and ((stable_pair_l _ _).and
        ((stable_edge _ _).and (Stable.const _)))) fun a => ?_
    refine ex_iff U ((Stable.const _).and ((stable_pair_r _ _).and
      ((Stable.const _).and (stable_edge _ _)))) fun b => ?_
    rw [opair_at,opair_at,eq_obj,eq_obj,edge_obj,edge_obj,both,both,both]
  obtain ⟨G,hG,h⟩ := relation U (product X X) (product Y Y) d
    (fun _ => Stable.any fun _ => Stable.any fun _ => Stable.any fun _ => Stable.any fun _ =>
      (Stable.eq _).and (Stable.const _))
    (fun _ => Stable.any fun _ => Stable.any fun _ => Stable.any fun _ => Stable.any fun _ =>
      (Stable.const _).and ((Stable.eq _).and (Stable.const _))) e
  have hv (x y a b) (hx : Edge (obj U g) x a) (hy : Edge (obj U g) y b) :
      Edge G (opair x y) (opair a b) :=
    (h ..).mpr ⟨(pair_iff U ..).mpr ⟨(f.bounds hx).1,(f.bounds hy).1⟩,
      (pair_iff U ..).mpr ⟨(f.bounds hx).2,(f.bounds hy).2⟩,_,_,_,_,rfl,rfl,hx,hy⟩
  refine ⟨G,⟨hG,fun z hz => ?_⟩,hv⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := (prod_iff U ..).mp hz
  obtain ⟨a,ha,h1⟩ := f.value hx
  obtain ⟨b,hb,h2⟩ := f.value hy
  refine ⟨_,⟨(pair_iff U ..).mpr ⟨ha,hb⟩,hv _ _ _ _ h1 h2⟩,fun t ht => ?_⟩
  obtain ⟨_,_,v,w,c,l,eq,rfl,hc,hl⟩ := (h ..).mp ht.2
  obtain ⟨rfl,rfl⟩ := (opair_eq U).mp eq
  rw [f.unique hc h1,f.unique hl h2]

def UniversalAt {U : Ultra A} (X D : Obj U) :=
  Arr D (product X X) X ∧ ∀ T, Arr T (product X X) X →
    ∃ F G, Arr F X X ∧ Arr G X X ∧
      ∀ x ∈ X, ∀ y ∈ X, ∀ z, Edge T (opair x y) z →
        ∃ a b, Edge F x a ∧ Edge G y b ∧ Edge D (opair a b) z

theorem change_square {X Y D : Obj U} (h : UniversalAt Y D) (e : Equip X Y) :
    ∃ E, UniversalAt X E := by
  obtain ⟨F,fs,fi⟩ := e
  have f := fs.1
  obtain ⟨G,g,inv⟩ := inverse U fs fi
  obtain ⟨P,hp,p⟩ := square_map U f
  obtain ⟨R,hr,r⟩ := compose U hp h.1
  obtain ⟨E,he,w⟩ := compose U hr g
  refine ⟨E,he,fun T ht => ?_⟩
  obtain ⟨Q,hq,q⟩ := square_map U g
  obtain ⟨M,hm,m⟩ := compose U hq ht
  obtain ⟨N,hn,n⟩ := compose U hm f
  obtain ⟨A₁,A₂,h₁,h₂,l⟩ := h.2 N hn
  obtain ⟨B₁,k₁,b₁⟩ := compose U f h₁
  obtain ⟨B₂,k₂,b₂⟩ := compose U f h₂
  obtain ⟨C₁,i₁,c₁⟩ := compose U k₁ g
  obtain ⟨C₂,i₂,c₂⟩ := compose U k₂ g
  refine ⟨C₁,C₂,i₁,i₂,fun x hx y hy z hz => ?_⟩
  obtain ⟨a,ha,xa⟩ := f.value hx
  obtain ⟨b,hb,yb⟩ := f.value hy
  obtain ⟨c,_,zc⟩ := f.value (ht.bounds hz).2
  have vv := n _ _ _ (m _ _ _ (q _ _ _ _ ((inv ..).mp xa) ((inv ..).mp yb)) hz) zc
  obtain ⟨u,v,hu,hv,hd⟩ := l a ha b hb c vv
  obtain ⟨s,_,hs⟩ := g.value (h₁.bounds hu).2
  obtain ⟨t,_,ht'⟩ := g.value (h₂.bounds hv).2
  exact ⟨s,t,c₁ _ _ _ (b₁ _ _ _ xa hu) hs,c₂ _ _ _ (b₂ _ _ _ yb hv) ht',
    w _ _ _ (r _ _ _ (p _ _ _ _ ((inv ..).mpr hs) ((inv ..).mpr ht')) hd) ((inv ..).mp zc)⟩
end IU.Model1636.Extension
