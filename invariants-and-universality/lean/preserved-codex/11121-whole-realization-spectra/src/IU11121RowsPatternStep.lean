import IU11121RowsBranchSelection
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
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

open IU11121.InternalTree
variable {D₀ : MeasuredIteration V Z J} {H₁ T₁ E₁ : W.obj}

variable {φ ψ : Formula} {σ : ℕ → V.obj}

local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {Φ N car : V.obj} {book : ScaleBook D₀}

variable {R : V.obj} {st : Forcing.Stage V.toSets}

variable {X₀ S₀ B₀ F₀ p₀ h₀ a₀ p₁ S₁ B₁ F₁ h₁ a₁ : V.obj}

variable {P : Presentation O} {τ : V.obj}

variable {L₀ L₁ Y₀ Y₁ : V.obj}

theorem pattern_step [Countable V.obj] (d : MeasuredIteration V Z J)
    (book : ScaleBook d) (mi : V.mem i J) (next : V.mem (V.succ i) J)
    (cal : StageCalibration (book.table.code i mi) κ (d.stages i).carrier (d.stages i).relation x y)
    (valD : ∀ w, V.mem w D → d.order.valid w)
    (tag : TaggedColumn V (book.table.code i mi).carrier i D T)
    (hq : d.order.valid q) (dq : Dom V.toSets q i)
    (pr : Forcing.Prefix V.toSets q i u) (pj : Forcing.Prefix V.toSets q (V.succ i) v)
    (same : ∀ G (g : Generic (d.stages i).forcing G), u ∈ G →
      g.name (V.app q i) = g.name n)
    (sub : V.sub F i)
    (old : Patterns V A F X L Y) (alts : PatternPrefix d book i u L Y)
    (sel : SelectedTables (book.table.code i mi) κ D L Y i x y n T U)
    (new : Patterns V A (V.adjoin F i) D L₁ Y₁) (joint : TableJoin V L U i L₁ Y₁) :
    PatternPrefix d book (V.succ i) v L₁ Y₁ := by
  intro l lv
  obtain ⟨r,rq,pl⟩ := lift_initial next hq pj lv
  obtain ⟨h,ph⟩ := prefix_exists V r i
  have hu := (rq.2.2.2 _ mi _ _ ph pr).1
  obtain ⟨a,f,w,b,ah,mf,fw,obs,pb,ab⟩ := alts _ hu
  obtain ⟨r',rr,pa⟩ := lift_initial mi rq.1 ph ah
  obtain ⟨G,g,ga⟩ := generate _ ah.1
  obtain ⟨k,B,mt,read⟩ := sel f mf w b fw pb
  have lab := read G g (g.weaker _ ga _ ab)
  rw [← same G g (g.weaker _ ga _ (ah.trans hu))] at lab
  obtain ⟨s,c,sr,mc,seen,step⟩ := local_stem_choice d book mi next cal valD tag
    (rr.trans rq) dq pa g ga mt lab
  obtain ⟨m,mm,em,key⟩ := joint f mf c _ (mt.2 _ mc).2
  have oldseen := obs.stronger (sr.trans (below_initial d mi rr.1 pa (Forcing.self ah.1)))
  have pat := em.shows (old.2.1 _ mf) (new.2.1 _ mm) oldseen seen
  obtain ⟨t,pt⟩ := prefix_exists V s (V.succ i)
  obtain ⟨z,pz⟩ := prefix_exists V (V.app (V.app U f) c) (V.succ i)
  have inc : V.sub (V.adjoin F i) (V.succ i) := by
    intro j mj
    exact (V.mem_succ _ _).mpr (((V.adjoin_iff _ _ _).mp mj).imp (sub _) id)
  exact ⟨t,m,_,z,((sr.trans rr).2.2.2 _ next _ _ pt pl).1,mm,key,
    pat.project (new.2.1 _ mm) inc next sr.1 pt,pz,step _ _ pt pz⟩

end
end IU11121.Spectra.FreshRows
