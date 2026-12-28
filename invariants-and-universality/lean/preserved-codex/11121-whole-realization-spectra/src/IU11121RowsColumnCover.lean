import IU11121RowsFiniteBack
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

theorem cover_column (d : MeasuredIteration V Z J) (mi : V.mem i J)
    (P : Presentation (d.stages i).forcing) (valid : ∀ w, V.mem w D → d.order.valid w)
    (col : ProjectedColumn V D i T) (g : Generic (d.stages i).forcing G₀)
    {L : g.Domain} (fin : FiniteSet (extension P g) L)
    (sub : (extension P g).sub L (g.name T)) :
    ∃ B, V.sub B D ∧ FiniteSet V B ∧ ∀ y, g.mem y L →
      ∃ w v x, V.mem w B ∧ Forcing.Prefix V.toSets w i v ∧ v ∈ G₀ ∧
        V.atPair w i x ∧ g.name x = y := by
  let W := extension P g
  let j := check P g
  have bc := ground_change P g
  obtain ⟨A,ra⟩ := V.relate D P.carrier (V.env i)
    (fun z => Forcing.Prefix V.toSets (z 0) (z 2) (z 1)) (by unfold Forcing.Prefix; sets16410)
  obtain ⟨E,Y,me,ev⟩ := IU11121.Extension.evaluation_map P g d.names
  change W.Map E (j d.names) Y at me
  obtain ⟨R,rr⟩ := W.relate L (j D) (push (j A) (push (filterObj P g) (push (j i) (W.env E))))
    (fun z => ∃ v x, W.atPair (z 2) (z 1) v ∧ W.mem v (z 3) ∧
      W.atPair (z 1) (z 4) x ∧ W.atPair (z 5) x (z 0)) (by sets16410)
  obtain ⟨f,mf,hit⟩ := select rr (by
    intro y my
    obtain ⟨w,v,x,mw,pv,vg,wx,rfl⟩ := (col.read g _).mp (sub _ my)
    have vx := (valid _ mw).2 _ _ wx
    have av := (ra.2 _ _ mw ((P.valid _).mpr (g.valid _ vg))).mpr pv
    have ee : W.atPair E (j x) (g.name x) := by
      rw [← ev x vx]
      exact (me.2 _ ((bc.mem _ _).mpr vx)).2
    exact ⟨_,(bc.mem _ _).mpr mw,j v,j x,(bc.edge _ _ _).mpr av,(in_filter P g _).mpr vg,
      (bc.edge _ _ _).mpr wx,ee⟩)
  obtain ⟨U,su,fu,all⟩ := finite_cover_by_map mf fin
  obtain ⟨B,sb,rfl⟩ := bc.finite_sub su fu
  refine ⟨B,sb,bc.reflect_finite fu,?_⟩
  intro y my
  obtain ⟨w,mw,eq⟩ := (bc.members _ _).mp (all _ my)
  obtain ⟨v,x,av,vg,wx,xy⟩ := hit _ my
  change W.atPair (j A) (W.app f y) v at av
  change W.atPair (W.app f y) (j i) x at wx
  rw [← eq] at av wx
  obtain ⟨u,ug,rfl⟩ := (filter_mem P g _).mp vg
  obtain ⟨i',t,h,ei,rfl⟩ := bc.entry wx
  obtain rfl := bc.inject ei
  have pv := (ra.2 _ _ (sb _ mw) ((P.valid _).mpr (g.valid _ ug))).mp ((bc.edge _ _ _).mp av)
  exact ⟨w,u,t,mw,pv,ug,h,(ev _ ((valid _ (sb _ mw)).2 _ _ h)).symm.trans (map_at me xy)⟩

end
end IU11121.Spectra.FreshRows
