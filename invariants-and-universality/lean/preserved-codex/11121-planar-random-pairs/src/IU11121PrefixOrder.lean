import IU11121PairJoin
set_option maxHeartbeats 9000000
set_option maxRecDepth 3500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
open IU11121.Extension (Controls)
open IU11121.Forcing (Intersection intersection)
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {A B C D E F K L M : N V}

def BelowStep (V : ZFCModel.{0}) (r n a : V.obj) :=
  V.app a n = V.empty ∧ ∀ m, V.mem m n → V.app a m = V.app r m

theorem below_step (mr : V.Map r V.omega V.two) (hn : V.mem n V.omega) :
    ∃ a, V.Map a (V.succ n) V.two ∧ BelowStep V r n a := by
  obtain ⟨T,hT⟩ := V.relate (V.succ n) V.two (push n (push V.empty (V.env r)))
    (fun z => (z 0 = z 2 ∧ z 1 = z 3) ∨ (z 0 ≠ z 2 ∧ V.atPair (z 4) (z 0) (z 1))) (by sets16410)
  obtain ⟨a,ma,val⟩ := select hT (by
    intro i hi
    by_cases h : i = n
    · exact ⟨_,(Forcing.two_iff V.laws _).mpr (.inl rfl),.inl ⟨h,rfl⟩⟩
    have e := mr.2 i (V.omega_ord.1 _ (V.laws.infinity.1.2 _ hn) i hi)
    exact ⟨_,e.1,.inr ⟨h,e.2⟩⟩)
  refine ⟨a,ma,((val _ ((V.mem_succ n n).mpr (.inr rfl))).resolve_right fun t => t.1 rfl).2,?_⟩
  intro i hi
  have z := (val i ((V.mem_succ _ _).mpr (.inl hi))).resolve_left
    (fun q => not_self V n ((show i = n from q.1) ▸ hi))
  exact (map_at mr z.2).symm

theorem first_check (mr : V.Map r V.omega V.two) (mt : V.Map t V.omega V.two)
    (hn : V.mem n V.omega) :
    FirstBit V t r n ↔ V.app t n = V.empty ∧ V.atPair r n V.one ∧
      ∀ m, V.mem m n → V.app t m = V.app r m := by
  have eq : V.atPair t n V.empty ↔ V.app t n = V.empty :=
    ⟨map_at mt,fun e => e ▸ (mt.2 _ hn).2⟩
  exact and_congr eq (and_congr_right fun _ => eq_below mt mr hn)

theorem step_cylinder (sx : Space V V.omega x)
    (mr : V.Map r V.omega V.two) (hn : V.mem n V.omega) (one : V.atPair r n V.one)
    (event : ∀ z, V.mem z d ↔ V.mem z x ∧ FirstBit V z r n)
    (st : BelowStep V r n a) : Cylinder V.toSets x (V.succ n) a d := by
  intro z
  rw [event]
  apply and_congr_right
  intro zx
  rw [first_check mr ((sx _).mp zx) hn]
  constructor
  · rintro ⟨f,_,e⟩ m hm
    rcases (V.mem_succ _ _).mp hm with h|rfl
    · exact (e _ h).trans (st.2 _ h).symm
    exact f.trans st.1.symm
  intro h
  exact ⟨(h _ ((V.mem_succ _ _).mpr (.inr rfl))).trans st.1,one,fun m hm =>
    (h m ((V.mem_succ _ _).mpr (.inl hm))).trans (st.2 _ hm)⟩

end
end IU11121.ProductSpace
