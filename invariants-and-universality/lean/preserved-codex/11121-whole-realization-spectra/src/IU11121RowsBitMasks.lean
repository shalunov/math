import IU11121RowsCheckedRealization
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

theorem bit_below (mf : FiniteSet V m) (sp : Space V m F) (bf : FiniteSet V b)
    (ts : TicketSet V F b X) (ma : V.sub (V.adjoin u i) m) (no : ¬V.mem i u)
    (mg : V.Map g u V.two) (mh : V.Map h (V.adjoin u i) V.two) (gh : V.sub g h)
    (mr : V.Map r (V.adjoin u i) V.two) (gr : V.sub g r)
    (lo : V.app h i = V.empty) (hi : V.app r i = V.one) :
    2 * weightBelow V X g = weightBelow V X h + weightBelow V X r := by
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
      exact one_ne V.laws (hi.symm.trans (t.symm.trans (l.trans lo)))
    intro z
    by_cases mx : V.mem z X
    · obtain ⟨w,j,mw,_,rfl⟩ := ts _ mx
      have mw' := (sp _).mp mw
      rw [below_pair ha,below_pair hb,below_pair hc,extend_read mg mh gh mw' ma,
        extend_read mg mr gr mw' ma,lo,hi]
      have mi := ma _ ((V.adjoin_iff _ _ _).mpr (.inr rfl))
      exact ⟨fun l => ((two_iff V.laws _).mp (mw'.2 _ mi).1).imp (fun e => ⟨mx,l.2,e⟩)
        (fun e => ⟨mx,l.2,e⟩),fun l => l.elim (fun e => ⟨mx,e.2.1⟩) (fun e => ⟨mx,e.2.1⟩)⟩
    rw [ha,hb,hc]
    simp only [mx,false_and,or_self]
  have fv := fin_sub mf ma
  have fu := fin_sub fv (show V.sub u (V.adjoin u i) from fun _ l => (V.adjoin_iff _ _ _).mpr (.inl l))
  rw [weight_read ha,weight_read hb,weight_read hc,eq,(size_of_map mg fu).2,
    (size_of_map mh fv).2,(size_of_map mr fv).2,adjoin_count fu no,exp_next]
  ring

theorem bit_masks (sc : Scale V.toSets Φ N) {k : Iℕ V}
    (sp : Space V (V.app N k.val) F) (bf : FiniteSet V b) (ts : TicketSet V F b X)
    (su : V.sub u (V.app N k.val)) (mg : V.Map g u V.two)
    (mi : V.mem i (V.app N k.val)) (no : ¬ V.mem i u) :
    ∃ h r, Check V.toSets .star N k.val g h ∧ Check V.toSets .star N k.val g r ∧
      V.atPair h i V.empty ∧ V.atPair r i V.one ∧
      2 * weightBelow V X g = weightBelow V X h + weightBelow V X r := by
  have ma : V.sub (V.adjoin u i) (V.app N k.val) := by
    intro x mx
    rcases (V.adjoin_iff _ _ _).mp mx with m|rfl
    · exact su _ m
    exact mi
  have um : V.sub u (V.adjoin u i) := fun _ l => (V.adjoin_iff _ _ _).mpr (.inl l)
  have mm : V.mem i (V.adjoin u i) := (V.adjoin_iff _ _ _).mpr (.inr rfl)
  have fm := finite_num V (sc.2.1.2 _ k.num).1
  have ck (h) (mh : V.Map h (V.adjoin u i) V.two) (gh : V.sub g h) :
      Check V.toSets .star N k.val g h := by
    refine (star_check sc k).mpr ⟨⟨_,ma,mh⟩,gh,?_⟩
    rw [(size_of_map mh (fin_sub fm ma)).2,(size_of_map mg (fin_sub fm su)).2,
      adjoin_count (fin_sub fm su) no]
    exact add_le_add_right ((plus_incr 1 ProductSpace.N.one_pos).le.trans (limit_gt k).le) _
  obtain ⟨h,mh,lo,lh⟩ := bit_extend mg no ((two_iff V.laws _).mpr (.inl rfl))
  obtain ⟨r,mr,hi,lr⟩ := bit_extend mg no ((two_iff V.laws _).mpr (.inr rfl))
  have gh := (graph_sub mg mh um).mpr lh
  have gr := (graph_sub mg mr um).mpr lr
  exact ⟨h,r,ck _ mh gh,ck _ mr gr,lo ▸ (mh.2 _ mm).2,hi ▸ (mr.2 _ mm).2,
    bit_below fm sp bf ts ma no mg mh gh mr gr lo hi⟩

end
end IU11121.Spectra.FreshRows
