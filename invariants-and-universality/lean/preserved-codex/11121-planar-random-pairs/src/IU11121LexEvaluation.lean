import IU11121PrefixOrder
set_option maxHeartbeats 9000000
set_option maxRecDepth 3500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
open IU11121.Extension (Controls)
open IU11121.Forcing (Intersection intersection)
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {A B C D E F K L M : N V}

variable {W : ZFCModel.{0}} (R : RandomOver V W k) {F' T : W.obj} {c' f' : V.obj}
variable (G : Data V R.bits R.space R.events c' f' R.ν)
variable (P : Data V V.omega x b c f g) (Lx : Lens V R.bits R.space V.omega x h p)

def BlockRead {V W : ZFCModel.{0}} {k : V.obj} (R : RandomOver V W k)
    (F' : W.obj) (h : V.obj) (T : W.obj) :=
  W.Map T W.omega W.two ∧ ∀ n, V.mem n V.omega → W.app T (R.old n) = W.app F' (R.old (V.app h n))

theorem lift_stream (mr : V.Map r V.omega V.two) : W.Map (R.old r) W.omega W.two := by
  have m := (lift_map R mr).1
  rwa [lift_omega,lift_two] at m

theorem lift_first (mr : V.Map r V.omega V.two) (mt : W.Map T W.omega W.two)
    (hn : V.mem n V.omega) :
    FirstBit W T (R.old r) (R.old n) ↔ W.app T (R.old n) = R.old V.empty ∧
      V.atPair r n V.one ∧ ∀ m, V.mem m n → W.app T (R.old m) = R.old (V.app r m) := by
  have one : R.old V.one = W.one := by
    change R.old (V.succ V.empty) = W.succ W.empty
    rw [lift_succ,lift_empty]
  rw [first_check (lift_stream R mr) mt (by rw [← lift_omega R,lift_mem]; exact hn),
    ← one,lift_edge,lift_empty]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro e m hm
    exact (e _ ((lift_mem R _ _).mpr hm)).trans ((lift_map R mr).2 _ (V.omega_ord.1 _ hn _ hm))
  intro e m hm
  obtain ⟨i,hi,rfl⟩ := (R.membership _ _).mp hm
  exact (e _ hi).trans ((lift_map R mr).2 _ (V.omega_ord.1 _ hn _ hi)).symm

include G P Lx

theorem read_step (arr : ArrayBit R F') (bl : BlockRead R F' h T)
    (mr : V.Map r V.omega V.two) (hn : V.mem n V.omega)
    (event : ∀ z, V.mem z d ↔ V.mem z x ∧ FirstBit V z r n) :
    ReadsEvent R V.omega h d ↔ FirstBit W T (R.old r) (R.old n) := by
  rw [lift_first R mr bl.1 hn]
  by_cases one : V.atPair r n V.one
  · obtain ⟨a,ma,st⟩ := below_step mr hn
    have fi := omega_init (V.laws.infinity.1.2 _ hn)
    rw [read_cylinder P R G arr Lx.mh Lx.ih fi ma (step_cylinder P.alg.1 mr hn one event st)]
    constructor
    · intro e
      refine ⟨?_,one,?_⟩
      · rw [bl.2 _ hn,e _ ((V.mem_succ _ _).mpr (.inr rfl)),st.1]
      intro m hm
      rw [bl.2 _ (V.omega_ord.1 _ hn _ hm),e _ ((V.mem_succ _ _).mpr (.inl hm)),st.2 _ hm]
    rintro ⟨e,_,s⟩ m hm
    rw [← bl.2 _ (fi.1 _ hm)]
    rcases (V.mem_succ _ _).mp hm with l|rfl
    · rw [s _ l,st.2 _ l]
    rw [st.1,e]
  have eq : d = V.empty := V.laws.ext _ _ fun z =>
    iff_of_false (fun e => one (((event _).mp e).2.2.1)) (V.laws.empty_spec _)
  subst d
  exact iff_of_false (avoids_null P R G (event_empty P.alg) P.empty Lx.mh Lx.ih) (fun e => one e.2.1)

theorem read_lex (arr : ArrayBit R F') (bl : BlockRead R F' h T)
    (mr : V.Map r V.omega V.two) (lower : LowerBits V x r a) :
    ReadsEvent R V.omega h a ↔ LexBit W T (R.old r) := by
  obtain ⟨U,hU⟩ := V.relate V.omega b (push x (V.env r))
    (fun z => ∀ t, V.mem t (z 1) ↔ V.mem t (z 2) ∧ FirstBit V t (z 3) (z 0))
    (by unfold FirstBit; treeCode V)
  obtain ⟨s,ms,ev⟩ := select hU (fun n hn => first_event P.alg r hn)
  have un : UnionSeq V.toSets s a := by
    intro z
    rw [lower]
    exact ⟨fun ⟨zx,n,hn,h⟩ => ⟨_,hn,(ev _ hn z).mpr ⟨zx,h⟩⟩,fun ⟨n,hn,h⟩ =>
      ⟨((ev _ hn z).mp h).1,n,hn,((ev _ hn z).mp h).2⟩⟩
  rw [read_union P R G Lx ms un]
  constructor
  · rintro ⟨n,hn,h⟩
    exact ⟨R.old n,by rw [← lift_omega R,lift_mem]; exact hn,
      (read_step R G P Lx arr bl mr hn (ev _ hn)).mp h⟩
  rintro ⟨n,hn,h⟩
  rw [← lift_omega R] at hn
  obtain ⟨z,hz,rfl⟩ := (R.membership _ _).mp hn
  exact ⟨z,hz,(read_step R G P Lx arr bl mr hz (ev _ hz)).mpr h⟩

end
end IU11121.ProductSpace
