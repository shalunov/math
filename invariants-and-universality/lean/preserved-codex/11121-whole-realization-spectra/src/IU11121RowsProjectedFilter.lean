import IU11121RowsLiftingBounds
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

variable {κ : Measured.Kind} {φ : Formula}
open IU11121.InternalTree
variable {c₀ e₀ a₀ b₀ c₁ e₁ a₁ b₁ h₀ h₁ B₀ B₁ : V.obj}
variable {ψ : Formula}

variable {st : V.obj → Forcing.Stage V.toSets}
variable {D₀ : MeasuredIteration V Z J}

def PrefixFilter (d : MeasuredIteration V Z J) (G : Set V.obj) (i : V.obj) : Set V.obj :=
  {q | ∃ p ∈ G, ∃ u, Forcing.Prefix V.toSets p i u ∧ Forcing.Refines (d.stages i).forcing u q}

theorem prefix_in (g : Generic D₀.order G₀) (mi : V.mem i J) (m : p ∈ G₀)
    (pr : Forcing.Prefix V.toSets p i u) : u ∈ PrefixFilter D₀ G₀ i :=
  ⟨p,m,u,pr,Forcing.self (valid_prefix (g.valid p m).1 mi pr).1⟩

theorem prefix_decisions [Countable V.obj] (g : Generic D₀.order G₀) (mi : V.mem i J)
    (A : V.obj) : ∃ q ∈ PrefixFilter D₀ G₀ i,
      DecidesAt (D₀.stages i).forcing (fun x => V.mem x A) q := by
  obtain ⟨X,hX⟩ := V.cut D₀.presentation.carrier (push i (V.env A))
    (fun z => ∃ u, Forcing.Prefix V.toSets (z 0) (z 1) u ∧ V.mem u (z 2))
    (by unfold Forcing.Prefix;sets16410)
  obtain ⟨p,pg,dec⟩ := g.ground X
  rcases dec with m|no
  · obtain ⟨_,u,pr,mu⟩ := (hX _).mp m
    exact ⟨u,prefix_in g mi pg pr,.inl mu⟩
  obtain ⟨q,pq⟩ := prefix_exists V p i
  refine ⟨q,prefix_in g mi pg pq,.inr ?_⟩
  intro r le mr
  obtain ⟨s,sp,pr⟩ := lift_initial mi (g.valid _ pg) pq le
  exact no s sp ((hX s).mpr ⟨(D₀.presentation.valid _).mpr sp.1,r,pr,mr⟩)

theorem prefix_generic [Countable V.obj] (g : Generic D₀.order G₀) (mi : V.mem i J) :
    Generic (D₀.stages i).forcing (PrefixFilter D₀ G₀ i) := by
  obtain ⟨P,_⟩ := D₀.read _ mi
  have val : ∀ p ∈ PrefixFilter D₀ G₀ i, (D₀.stages i).forcing.valid p := by
    rintro q ⟨_,_,_,_,le⟩
    exact le.2.1
  have gr := prefix_decisions g mi
  obtain ⟨q,mq,_⟩ := gr V.empty
  refine ⟨⟨q,mq⟩,val,?_,?_,gr,fun σ φ => internal_decide val gr (internal_forces P σ φ),
    fun σ φ => internal_decide val gr (internal_bad P σ φ)⟩
  · rintro x ⟨p,pg,u,pu,ux⟩ y xy
    exact ⟨p,pg,u,pu,ux.trans xy⟩
  rintro x ⟨p,pg,u,pu,ux⟩ y ⟨r,rg,v,rv,vy⟩
  obtain ⟨s,sg,sp,sr⟩ := g.directed _ pg _ rg
  obtain ⟨w,sw⟩ := prefix_exists V s i
  exact ⟨w,prefix_in g mi sg sw,((sp.2.2.2 i mi w u sw pu).1).trans ux,
    ((sr.2.2.2 i mi w v sw rv).1).trans vy⟩

theorem split_prefix_models (h : ConZFC) :
    ∃ V : ZFCModel.{0}, Countable V.obj ∧ V.GCH ∧ ∃ Z, Forcing.Split V.toSets Z ∧
      ∃ d : MeasuredIteration V Z V.omegaTwo, ∃ G, Generic d.order G ∧
        ∀ i, V.mem i V.omegaTwo → Generic (d.stages i).forcing (PrefixFilter d G i) := by
  obtain ⟨V,ct,gch,Z,split,d,G,_,g,_⟩ := split_iteration h
  exact ⟨V,ct,gch,Z,split,d,G,g,fun _ mi => prefix_generic g mi⟩

end
end IU11121.Spectra.FreshRows
