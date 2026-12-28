import IU11121RowsMaskCost
import IU11121RowsBitSplit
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

theorem adjoin_count (fu : FiniteSet V u) (no : ¬V.mem i u) :
    number V (V.adjoin u i) = number V u + 1 := by
  rw [← singleton_count V i]
  apply sum_count fu (fin_single V i)
  · intro a l r
    exact no (((singleton_iff V.laws _ _).mp r) ▸ l)
  intro a
  rw [V.adjoin_iff,singleton_iff V.laws]

theorem extend_read (mg : V.Map g u V.two) (mh : V.Map h (V.adjoin u i) V.two)
    (gh : V.sub g h) (mw : V.Map w m V.two) (uw : V.sub (V.adjoin u i) m) :
    V.sub h w ↔ V.sub g w ∧ V.app w i = V.app h i := by
  rw [graph_sub mh mw uw]
  constructor
  · intro e
    exact ⟨join_sub (V:=V) gh ((graph_sub mh mw uw).mpr e),
      e _ ((V.adjoin_iff _ _ _).mpr (.inr rfl))⟩
  rintro ⟨s,eq⟩ j mj
  rcases (V.adjoin_iff _ _ _).mp mj with mu|rfl
  · have p := (mg.2 _ mu).2
    exact (map_at mw (s _ p)).trans (map_at mh (gh _ p)).symm
  exact eq

theorem below_pair (read : BelowMask V X g Y) :
    V.mem (V.ordered w j) Y ↔ V.mem (V.ordered w j) X ∧ V.sub g w := by
  rw [read]
  refine and_congr_right fun _ => ⟨?_,fun s => ⟨_,_,rfl,s⟩⟩
  rintro ⟨w',j',eq,s⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) eq
  exact s

theorem split_weight (mf : FiniteSet V m) (sp : Space V m F) (bf : FiniteSet V b)
    (ts : TicketSet V F b X) (ma : V.sub (V.adjoin u i) m) (no : ¬V.mem i u)
    (mg : V.Map g u V.two) (mh : V.Map h (V.adjoin u i) V.two) (gh : V.sub g h) :
    ∃ r, V.Map r (V.adjoin u i) V.two ∧ V.sub g r ∧
      2 * weightBelow V X g = weightBelow V X h + weightBelow V X r := by
  have uv : V.sub u (V.adjoin u i) := fun _ l => (V.adjoin_iff _ _ _).mpr (.inl l)
  have mi : V.mem i (V.adjoin u i) := (V.adjoin_iff _ _ _).mpr (.inr rfl)
  have bf' : ∃ a, V.mem a V.two ∧ V.app h i ≠ a ∧
      ∀ x, V.mem x V.two → x = V.app h i ∨ x = a := by
    rcases (two_iff V.laws _).mp (mh.2 _ mi).1 with e|e
    · exact ⟨V.one,(two_iff V.laws _).mpr (.inr rfl),by rw [e]; exact (one_ne V.laws).symm,
        fun x mx => by rw [e]; exact (two_iff V.laws _).mp mx⟩
    exact ⟨V.empty,(two_iff V.laws _).mpr (.inl rfl),by rw [e]; exact one_ne V.laws,
      fun x mx => by rw [e]; exact ((two_iff V.laws _).mp mx).symm⟩
  obtain ⟨a,ba,ne,all⟩ := bf'
  obtain ⟨r,mr,er,pr⟩ := bit_extend mg no ba
  have gr := (graph_sub mg mr uv).mpr pr
  refine ⟨r,mr,gr,?_⟩
  obtain ⟨A,ha⟩ := below_exists V X g
  obtain ⟨B,hb⟩ := below_exists V X h
  obtain ⟨C,hc⟩ := below_exists V X r
  have fx := ticket_fin (finite_space mf sp) bf ts
  have fb := fin_sub fx (show V.sub B X from fun _ l => ((hb _).mp l).1)
  have fc := fin_sub fx (show V.sub C X from fun _ l => ((hc _).mp l).1)
  have eq : number V A = number V B + number V C := by
    apply sum_count fb fc
    · intro z mb mc
      obtain ⟨w,j,mw,_,rfl⟩ := ts _ ((hb _).mp mb).1
      have mw' := (sp _).mp mw
      have l := ((extend_read mg mh gh mw' ma).mp ((below_pair hb).mp mb).2).2
      have t := ((extend_read mg mr gr mw' ma).mp ((below_pair hc).mp mc).2).2
      exact ne (l.symm.trans (t.trans er))
    intro z
    by_cases mx : V.mem z X
    · obtain ⟨w,j,mw,_,rfl⟩ := ts _ mx
      have mw' := (sp _).mp mw
      rw [below_pair ha,below_pair hb,below_pair hc,extend_read mg mh gh mw' ma,
        extend_read mg mr gr mw' ma,er]
      exact ⟨fun l => (all _ (mw'.2 _ (ma _ mi)).1).imp (fun e => ⟨mx,l.2,e⟩)
        (fun e => ⟨mx,l.2,e⟩),fun l => l.elim (fun e => ⟨mx,e.2.1⟩) (fun e => ⟨mx,e.2.1⟩)⟩
    rw [ha,hb,hc]
    simp only [mx,false_and,or_self]
  have fv := fin_sub mf ma
  have fu := fin_sub fv uv
  rw [weight_read ha,weight_read hb,weight_read hc,eq,(size_of_map mg fu).2,
    (size_of_map mh fv).2,(size_of_map mr fv).2,adjoin_count fu no,exp_next]
  ring

end
end IU11121.Spectra.FreshRows
