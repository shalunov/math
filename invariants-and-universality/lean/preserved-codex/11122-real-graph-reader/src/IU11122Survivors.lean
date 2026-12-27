import IU11122ChartRays

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}

variable {m α β δ γ π ρ θ : V.obj} {A₀ B₀ C₀ D₀ M₀ N₀ : N V}

theorem stronger_low (cy : Normalized V y) (ma : V.mem a y) (mb : V.mem b y) :
    ∃ p, V.mem p y ∧ ∀ w, Cut V.toSets w → V.mem p w → V.mem a w ∧ V.mem b w := by
  by_cases l : RatLT V.toSets a b
  · exact ⟨b,mb,fun _ cw m => ⟨cw.2.2 _ _ (normal_mem cy ma).1 m l,m⟩⟩
  exact ⟨a,ma,fun _ cw m => ⟨m,Classical.byContradiction fun n =>
    l (chart_cross cw m (normal_mem cy mb).1 n)⟩⟩

theorem stronger_high (ma : Above4 V y a) (mb : Above4 V y b) :
    ∃ q, Above4 V y q ∧ ∀ w, Cut V.toSets w → ¬ V.mem q w → ¬ V.mem a w ∧ ¬ V.mem b w := by
  by_cases l : RatLT V.toSets a b
  · exact ⟨a,ma,fun _ cw n => ⟨n,fun m => n (cw.2.2 _ _ ma.1 m l)⟩⟩
  exact ⟨b,mb,fun _ cw n => ⟨fun m => l (chart_cross cw m mb.1 n),n⟩⟩

theorem close_step (ch : CantorChart V d I F) (su : V.sub U (V.power V.omega))
    (cy : Normalized V y) (mn : V.mem n V.omega) (cl : ClosePrefix V U F y b n) :
    ∃ v, V.sub v V.omega ∧ ClosePrefix V U F y v (V.succ n) := by
  obtain ⟨u,hu⟩ := V.cut n (V.env b) (fun z => V.mem (z 0) (z 1)) (D.atom V 0 1)
  obtain ⟨v,hv⟩ := V.cut (V.succ n) (push b (V.env n))
    (fun z => V.mem (z 0) (z 1) ∨ z 0 = z 2) (by int16410)
  have mv : V.mem n v := (hv _).mpr ⟨(V.mem_succ _ _).mpr (.inr rfl),.inr rfl⟩
  have nu : ¬ V.mem n u := fun h => not_self V n ((hu _).mp h).1
  have uv : V.sub u V.omega := fun _ h => V.omega_ord.1 _ mn _ ((hu _).mp h).1
  have vv : V.sub v V.omega := fun _ h =>
    V.omega_ord.1 _ (V.laws.infinity.1.2 _ mn) _ ((hv _).mp h).1
  by_cases ok : ClosePrefix V U F y u (V.succ n)
  · exact ⟨u,uv,ok⟩
  unfold ClosePrefix at ok
  simp only [not_forall] at ok
  obtain ⟨a,t,ma,ht,no⟩ := ok
  refine ⟨v,vv,?_⟩
  intro p q mp hq
  obtain ⟨s,ms,ls⟩ := stronger_low cy ma mp
  obtain ⟨r,mr,lr⟩ := stronger_high ht hq
  obtain ⟨c,w,mc,bc,ec,sw,rw⟩ := cl s r ms mr
  have cw := (chart_normal ch ((V.laws.power_spec _ _).mp (su _ mc))).1
  rw [map_at ch.2.2.1 ec] at cw
  have a1 := ls w cw sw
  have b1 := lr w cw rw
  by_cases k : V.mem n c
  · refine ⟨c,w,mc,(same_bits_succ _ _ _ _).mpr ⟨?_,iff_of_true mv k⟩,ec,a1.2,b1.2⟩
    intro i mi
    have ne : i ≠ n := fun h => not_self V n (h ▸ mi)
    exact (hv _).trans ((and_iff_right ((V.mem_succ _ _).mpr (.inl mi))).trans
      ((or_iff_left ne).trans (bc i mi)))
  have uc : SameBits V u c (V.succ n) := (same_bits_succ _ _ _ _).mpr
    ⟨fun i mi => (hu _).trans ((and_iff_right mi).trans (bc i mi)),iff_of_false nu k⟩
  exact (no ⟨c,w,mc,uc,ec,a1.1,b1.1⟩).elim

theorem close_mono (cl : ClosePrefix V U F y b m) (sub : V.sub n m) :
    ClosePrefix V U F y b n := by
  intro p q mp hq
  obtain ⟨c,w,mc,eq,e,h⟩ := cl _ _ mp hq
  exact ⟨c,w,mc,fun i mi => eq i (sub i mi),e,h⟩

theorem separate_children (ch : CantorChart V d I F) (su : V.sub U (V.power V.omega))
    (cy : Normalized V y) (i : N V) (sb : V.sub b V.omega) (sc : V.sub c V.omega)
    (cb : ClosePrefix V U F y b (V.succ i.val)) (cc : ClosePrefix V U F y c (V.succ i.val))
    (same : SameBits V b c i.val) (nb : ¬ V.mem i.val b) (mc : V.mem i.val c) : False := by
  obtain ⟨f,hf,_⟩ := ch.2.2.2 b sb
  obtain ⟨g,hg,_⟩ := ch.2.2.2 c sc
  rw [← next_val] at cb cc
  have pp := scale_positive ch.1 (i+1)
  have pu : PosRat V.toSets (bandRat ch.1 hf true (i+1)) := positive (next_pos _) pp
  have k : RatLT V.toSets (bandRat ch.1 hf true (i+1)) (bandRat ch.1 hg false (i+1)) := by
    apply (frac_lt (A := numerator4 hf (i+1)+1) (C := numerator4 hg (i+1)) pp pp).mpr
    rw [((num_step hf i).resolve_left (fun h => nb h.1)).2,
        ((num_step hg i).resolve_right (fun h => h.1 mc)).2,prefix_num hf hg i same]
    exact times_lt (plus_incr _ N.one_pos) pp
  have no : ¬ V.mem (bandRat ch.1 hf true (i+1)) y := by
    apply lower_closure ch su cy cb
    intro u sub eq hit
    obtain ⟨h,hh,lim⟩ := ch.2.2.2 u sub
    have bad := band_upper ch.1 hh lim hit (i+1)
    unfold bandRat at bad
    rw [← prefix_num hf hh (i+1) eq] at bad
    exact rat_irrefl pu bad
  obtain ⟨q,pq,l,r⟩ := rate_between pu (lt_pos pu k) k
  refine upper_closure ch su cy cc (q := q) ?_ ⟨pq,_,pu,no,l⟩
  intro u sub eq
  obtain ⟨h,hh,lim⟩ := ch.2.2.2 u sub
  refine (limit4_spec ch.1 hh lim).mpr ⟨pq,i+1,?_⟩
  unfold bandRat
  rw [← prefix_num hg hh (i+1) eq]
  exact r

end
end IU11122
