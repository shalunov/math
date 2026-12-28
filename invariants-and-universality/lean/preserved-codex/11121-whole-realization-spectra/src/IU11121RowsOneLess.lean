import IU11121RowsTicketSplit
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

theorem number_mono (ff : FiniteSet V F) (sub : V.sub X F) :
    number V X ≤ number V F :=
  (number_le (fin_sub ff sub) ff).mp (sub_bound sub)

theorem one_less (mf : FiniteSet V m) (sp : Space V m F) (bf : FiniteSet V b)
    (ts : TicketSet V F b X) (ms : Mask V.toSets m s) (mh : Mask V.toSets m h)
    (sh : V.sub s h) (ne : s ≠ h) :
    ∃ g r, Mask V.toSets m g ∧ Mask V.toSets m r ∧ V.sub s g ∧ V.sub s r ∧
      number V h = number V g + 1 ∧ number V r = number V h ∧
      2 * weightBelow V X g = weightBelow V X h + weightBelow V X r := by
  obtain ⟨v,_,sv⟩ := ms
  obtain ⟨t,tm,ht⟩ := mh
  have vt : V.sub v t := fun j mj => (pair_domain ht (sh _ (sv.2 _ mj).2)).1
  have ex : ∃ i, V.mem i t ∧ ¬V.mem i v := by
    by_contra! no
    have e := V.laws.ext v t fun j => ⟨vt j,no j⟩
    subst t
    exact ne (V.map_ext ht sv ((graph_sub sv ht vt).mp sh)).symm
  obtain ⟨i,mi,no⟩ := ex
  obtain ⟨u,rd⟩ := V.cut t (V.env i) (fun z => z 0 ≠ z 1) (by sets16410)
  have ut : V.sub u t := fun _ l => ((rd _).mp l).1
  have vu : V.sub v u := fun j mj => (rd _).mpr ⟨vt _ mj,fun e => no ((show j=i from e) ▸ mj)⟩
  have nu : ¬V.mem i u := fun l => ((rd _).mp l).2 rfl
  have eq : V.adjoin u i = t := by
    apply V.laws.ext
    intro j
    rw [V.adjoin_iff]
    refine ⟨fun l => l.elim (ut _) (fun e => e.symm ▸ mi),fun l => ?_⟩
    by_cases e : j=i
    · exact .inr e
    exact .inl ((rd _).mpr ⟨l,e⟩)
  obtain ⟨g,mg,ev⟩ := restrict_map ht ut
  have gh := (graph_sub mg ht ut).mpr (fun j mj => (ev _ mj).symm)
  have sg := (graph_sub sv mg vu).mpr (fun j mj =>
    (ev _ (vu _ mj)).trans ((graph_sub sv ht vt).mp sh _ mj))
  have ft := fin_sub mf tm
  have fu := fin_sub ft ut
  have cnt : number V t = number V u + 1 := eq ▸ adjoin_count fu nu
  have mr : ∃ r, V.Map r t V.two ∧ V.sub g r ∧
      2 * weightBelow V X g = weightBelow V X h + weightBelow V X r := by
    rw [← eq] at tm ht ⊢
    exact split_weight mf sp bf ts tm nu mg ht gh
  obtain ⟨r,rm,gr,tot⟩ := mr
  refine ⟨g,r,⟨u,join_sub (V:=V) ut tm,mg⟩,⟨t,tm,rm⟩,sg,join_sub (V:=V) sg gr,?_,?_,tot⟩
  · rw [(size_of_map ht ft).2,(size_of_map mg fu).2,cnt]
  rw [(size_of_map rm ft).2,(size_of_map ht ft).2]

theorem loss_step {a b c E T D : Iℕ V} (ih : T + E ≤ a + D * E)
    (split : 2 * a = b + c) (sibling : c ≤ T + E) :
    T + E ≤ b + (D * 2) * E := by
  apply le_of_add_le_add_right (a:=c)
  calc
    _ ≤ T + E + (T + E) := add_le_add_right sibling _
    _ ≤ a + D*E + (a + D*E) := add_le_add ih ih
    _ = 2 * a + (D * 2) * E := by ring
    _ = _ := by rw [split];ring

end
end IU11121.Spectra.FreshRows
