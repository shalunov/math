import IU11121RowsOptimal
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


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {R : V.obj} {side : Bool}

open IU11121 (PosRat RatLT)
variable {z₀ z₁ l₀ r₀ l₁ r₁ l₂ r₂ : V.obj}

variable {d₀ d₁ w₀ w₁ U₀ U₁ : V.obj}

variable {b' c' g' : V.obj}

open IU16410.CohenRealization
variable {ι : V.obj → W.obj} {G₀ : Set V.obj}
variable {F₁ Z₁ w₁' J₁ : W.obj}

theorem BaseChange.unpair (bc : BaseChange V W ι) {a b : W.obj}
    (e : ι x = W.ordered a b) :
    ∃ u v, x = V.ordered u v ∧ ι u = a ∧ ι v = b := by
  obtain ⟨T,tr,m⟩ := ground_transitive_cover V x
  have l := (bc.mem _ _).mpr m
  rw [e] at l
  obtain ⟨ma,mb⟩ := parts_in_hull (bc.transitive tr) l
  obtain ⟨u,_,rfl⟩ := (bc.members _ _).mp ma
  obtain ⟨v,_,rfl⟩ := (bc.members _ _).mp mb
  exact ⟨u,v,bc.inject (e.trans (bc.ordered _ _).symm),rfl,rfl⟩

theorem BaseChange.tape (bc : BaseChange V W ι) (mp : V.Map p T A) :
    MatchesTape W (ι p) (ι T) (ι s) (ι w) ↔ MatchesTape V p T s w := by
  constructor
  · intro m t i n g P y mt ts ct sy j b e miss
    have c : InternalTree.Cell W.toSets (ι p) (ι t) (ι i) (ι n) (ι g) (ι P) := by
      change W.app (ι p) (ι t) = _
      change V.app p t = V.ordered i (V.ordered n (V.ordered g P)) at ct
      rw [bc.app mp mt,ct,bc.ordered,bc.ordered,bc.ordered]
    have d := m _ _ _ _ _ _ ((bc.mem _ _).mpr mt) ((bc.sub _ _).mpr ts) c
      ((bc.edge _ _ _).mpr sy) _ _ ((bc.edge _ _ _).mpr e) (fun h => miss ((bc.edge _ _ _).mp h))
    rw [← bc.ordered] at d
    exact (bc.edge _ _ _).mp d
  intro m t i n g P y mt ts ct sy j b e miss
  obtain ⟨t,mt₀,rfl⟩ := (bc.members _ _).mp mt
  change W.app (ι p) (ι t) = W.ordered i (W.ordered n (W.ordered g P)) at ct
  rw [bc.app mp mt₀] at ct
  obtain ⟨i,u,eu,rfl,z⟩ := bc.unpair ct
  obtain ⟨n,v,rfl,rfl,z'⟩ := bc.unpair z
  obtain ⟨g,P,rfl,rfl,rfl⟩ := bc.unpair z'
  obtain ⟨a,y,k,ei,rfl⟩ := bc.entry sy
  obtain rfl := bc.inject ei
  obtain ⟨j,b,l,rfl,rfl⟩ := bc.entry e
  rw [← bc.ordered]
  exact (bc.edge _ _ _).mpr (m _ _ _ _ _ _ mt₀ ((bc.sub _ _).mp ts) eu k _ _ l
    (fun h => miss ((bc.edge _ _ _).mpr h)))

theorem BaseChange.run (bc : BaseChange V W ι) (mp : V.Map p T A) :
    RunsForever W (ι p) (ι T) (ι w) ↔ RunsForever V p T w := by
  constructor
  · intro hit i mi
    obtain ⟨a,v,ma,av,m⟩ := hit _ ((bc.nat _).mpr mi)
    obtain ⟨s,ms,rfl⟩ := (bc.members _ _).mp ma
    obtain ⟨j,y,e,k,_⟩ := bc.entry av
    obtain rfl := bc.inject k
    exact ⟨s,y,ms,e,(bc.tape mp).mp m⟩
  intro hit i mi
  obtain ⟨j,mj,rfl⟩ := bc.naturals mi
  obtain ⟨s,y,ms,e,h⟩ := hit j mj
  exact ⟨_,_,(bc.mem _ _).mpr ms,(bc.edge _ _ _).mpr e,(bc.tape mp).mpr h⟩

end
end IU11121.Spectra.FreshRows
