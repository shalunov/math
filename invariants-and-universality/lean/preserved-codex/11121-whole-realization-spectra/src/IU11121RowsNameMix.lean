import IU11121RowsFrontier
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}

open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {P : Presentation O} {G₀ : Set V.obj}

theorem mix_names (anti : ApartConditions V P.edges A) (mf : V.Map f A B) :
    ∃ n, ∀ (G : Set V.obj) (g : Generic O G) p, V.mem p A → p ∈ G →
      g.name n = g.name (V.app f p) := by
  obtain ⟨U,tr,mb⟩ := ground_transitive_cover V B
  obtain ⟨T,hT⟩ := V.cartesian U P.carrier
  obtain ⟨n,hn⟩ := V.cut T (push A (push f (V.env P.edges)))
    (fun z => ∃ u q i a t, z 0 = V.ordered u q ∧ V.mem i (z 1) ∧
      V.atPair (z 2) i a ∧ V.atPair a u t ∧ V.atPair (z 3) q t ∧ V.atPair (z 3) q i)
    (by sets16410)
  refine ⟨n,?_⟩
  intro G g p mp pg
  apply extensional P g
  intro z
  rw [g.members z n,g.members z (V.app f p)]
  constructor
  · rintro ⟨w,r,rg,m,rfl⟩
    obtain ⟨_,u,q,i,a,t,e,mi,ai,at',qt,qi⟩ := (hn _).mp m
    change V.ordered w r = V.ordered u q at e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) e
    obtain ⟨b,_,bp,br⟩ := g.directed _ pg _ rg
    obtain rfl := anti p i b mp mi ((P.edge _ _).mpr bp)
      ((P.edge _ _).mpr (br.trans ((P.edge _ _).mp qi)))
    refine ⟨w,t,g.weaker _ rg _ ((P.edge _ _).mp qt),?_,rfl⟩
    rw [map_at mf (show V.atPair f _ a from ai)]
    exact at'
  rintro ⟨w,t,tg,m,rfl⟩
  obtain ⟨q,qg,qp,qt⟩ := g.directed _ pg _ tg
  have wu := trans_child (R:=O) tr (tr _ mb _ (mf.2 _ mp).1)
    (p:=t) ⟨t,self (g.valid _ tg),m⟩
  exact ⟨w,q,qg,(hn _).mpr ⟨(product_entry hT _ _).mpr ⟨wu,(P.valid _).mpr qp.1⟩,
    w,q,p,_,t,rfl,mp,(mf.2 _ mp).2,m,(P.edge _ _).mpr qt,(P.edge _ _).mpr qp⟩,rfl⟩

end
end IU11121.Spectra.FreshRows
