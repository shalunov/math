import IU11121RowsTallyScale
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
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

variable {a₀ b₀ c₀ : V.obj → Iℕ V}

theorem merge_parts (mf : V.Map f X I) (mg : V.Map g Y I)
    (dis : Disjoint V.toSets X Y) (un : UnionOf V.toSets X Y Z) :
    ∃ h, V.Map h Z I ∧ ∀ i S T U, CountPart V f i S → CountPart V g i T →
      CountPart V h i U → UnionOf V.toSets S T U := by
  obtain ⟨R,rr⟩ := V.relate Z I (push f (V.env g))
    (fun z => V.atPair (z 2) (z 0) (z 1) ∨ V.atPair (z 3) (z 0) (z 1)) (by sets16410)
  obtain ⟨h,mh,ev⟩ := select rr (by
    intro z mz
    rcases (un _).mp mz with x|y
    · exact ⟨_,(mf.2 _ x).1,.inl (mf.2 _ x).2⟩
    exact ⟨_,(mg.2 _ y).1,.inr (mg.2 _ y).2⟩)
  have e (z) (mz : V.mem z Z) : V.atPair f z (V.app h z) ∨ V.atPair g z (V.app h z) := ev _ mz
  refine ⟨h,mh,?_⟩
  intro i S T U hs ht hu z
  rw [hs,ht,hu]
  constructor
  · intro hx
    have d := e _ (pair_domain mh hx).1
    rwa [map_at mh hx] at d
  rintro (x|y)
  · have mx := (pair_domain mf x).1
    have mz := (un _).mpr (.inl mx)
    have t := (e z mz).resolve_right (fun l => dis _ mx (pair_domain mg l).1)
    have eq := (map_at mf t).symm.trans (map_at mf x)
    exact eq ▸ (mh.2 _ mz).2
  have my := (pair_domain mg y).1
  have mz := (un _).mpr (.inr my)
  have t := (e z mz).resolve_left (fun l => dis _ (pair_domain mf l).1 my)
  have eq := (map_at mg t).symm.trans (map_at mg y)
  exact eq ▸ (mh.2 _ mz).2

theorem tally_add (a : Tally V I a₀ α) (b : Tally V I b₀ β) :
    Tally V I (fun i => a₀ i + b₀ i) (α+β) := by
  obtain ⟨X,f,_,px,fx,mf,ex,xf⟩ := tally_tag a (fin_single V V.empty)
  obtain ⟨Y,g,_,py,fy,mg,ey,yg⟩ := tally_tag b (fin_single V V.one)
  have dis : Disjoint V.toSets X Y := by
    intro z mx my
    obtain ⟨x,t,_,mt,e⟩ := (px _).mp mx
    obtain ⟨y,u,_,mu,d⟩ := (py _).mp my
    have tu := (ordered_inj (M:=V) (e.symm.trans d)).2
    exact one_ne V.laws (((singleton_iff V.laws _ _).mp mu).symm.trans
      (tu.symm.trans ((singleton_iff V.laws _ _).mp mt)))
  obtain ⟨Z,un⟩ := union_set V X Y
  obtain ⟨h,mh,all⟩ := merge_parts mf mg dis un
  refine ⟨Z,h,finite_union fx fy un,mh,?_,?_⟩
  · rw [sum_count fx fy dis un,ex,ey,singleton_count,singleton_count,mul_one,mul_one]
  intro i U mi hu
  obtain ⟨S,hs⟩ := part_exists mf i
  obtain ⟨T,ht⟩ := part_exists mg i
  have sub := part_sub mf hs
  have sy := part_sub mg ht
  rw [sum_count (fin_sub fx sub) (fin_sub fy sy)
    (fun _ x y => dis _ (sub _ x) (sy _ y)) (all _ _ _ _ hs ht hu),
    xf _ _ mi hs,yg _ _ mi ht,singleton_count,singleton_count,mul_one,mul_one]

theorem tally_unique (a : Tally V I a₀ α) (b : Tally V I a₀ β) : α = β :=
  le_antisymm (tally_le a b (fun _ _ => le_rfl)) (tally_le b a (fun _ _ => le_rfl))

end
end IU11121.Spectra.FreshRows
