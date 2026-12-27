import IU11122CylinderSample
set_option maxHeartbeats 8500000
set_option maxRecDepth 3400
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L : N V}

variable {m T H U W : V.obj}

/-- A total finite-table rule. Use the largest positive accepted index,
falling back to the virtual zero even for inconsistent answer patterns. -/
def Round (V : ZFCModel.{0}) (F u T m a : V.obj) :=
  V.mem a m ∧ (a = V.empty ∨ Hit V F u T a) ∧
    ∀ i, V.mem i m → Hit V F u T i → ¬ V.mem a i

theorem dRound (V : ZFCModel.{0}) (F u T m a : Nat) :
    V.D (fun z => Round V (z F) (z u) (z T) (z m) (z a)) := by
  unfold Round
  repeat' first | apply dHit | apply D.atom | apply D.both | apply D.either |
    apply D.neg | apply D.imp | apply D.every
  all_goals treeCode V; exact 0

theorem round_exists (F u T : V.obj) (mm : V.mem m V.omega) (mp : V.mem V.empty m) :
    ∃ a, Round V F u T m a := by
  obtain ⟨S,hS⟩ := V.cut m (push F (push u (V.env T)))
    (fun z => Hit V (z 1) (z 2) (z 3) (z 0)) (dHit V 1 2 3 0)
  by_cases ex : ∃ i, V.mem i m ∧ V.mem i S
  · obtain ⟨i,hi,si,top⟩ := bounded_last V S mm ex
    exact ⟨i,hi,.inr ((hS _).mp si).2,fun k hk h => top k hk ((hS k).mpr ⟨hk,h⟩)⟩
  exact ⟨V.empty,mp,.inl rfl,fun k hk h => (ex ⟨k,hk,(hS k).mpr ⟨hk,h⟩⟩).elim⟩

theorem round_unique {F : V.obj} (mm : V.mem m V.omega)
    (ra : Round V F u T m a) (rd : Round V F u T m d) : a = d := by
  rcases V.omega_ord.2.2 _ _ (V.omega_ord.1 _ mm _ ra.1) (V.omega_ord.1 _ mm _ rd.1)
      with e|l|l
  · exact e
  · exact (ra.2.2 d rd.1 (rd.2.1.resolve_left (fun e => V.laws.empty_spec _ (e ▸ l))) l).elim
  · exact (rd.2.2 a ra.1 (ra.2.1.resolve_left (fun e => V.laws.empty_spec _ (e ▸ l))) l).elim

theorem change_bits {F L : V.obj} (ra : Round V F u T m a)
    (agree : ∀ i v, V.mem i u → (V.atPair F i v ↔ V.atPair L i v)) :
    Round V L u T m a := by
  have ht (i) : Hit V F u T i ↔ Hit V L u T i := by
    unfold Hit
    refine exists_congr fun e => exists_congr fun z =>
      and_congr_right fun _ => and_congr_right fun _ =>
        forall_congr' fun k => forall_congr' fun hk => exists_congr fun v => ?_
    exact and_congr (agree k v hk) Iff.rfl
  exact ⟨ra.1,ra.2.1.imp_right (ht _).mp,fun i hi h => ra.2.2 i hi ((ht i).mpr h)⟩

def Simple (V : ZFCModel.{0}) (x u T m : V.obj) :=
  ∃ L B, V.Map L x B ∧ FiniteSet V B ∧
    (∀ F, V.mem F x → ∃ a, Round V F u T m a ∧ V.app L F = V.ordered a m ∧
      Ratio V.toSets (V.app L F) a m) ∧
    (∀ F Z, V.mem F x → V.mem Z x →
      (∀ i v, V.mem i u → (V.atPair F i v ↔ V.atPair Z i v)) → V.app L F = V.app L Z)

theorem simple (x u T : V.obj) (mm : V.mem m V.omega) (mp : V.mem V.empty m) :
    Simple V x u T m := by
  obtain ⟨B,hB⟩ := V.cartesian m (V.singleton m)
  obtain ⟨R,hR⟩ := V.relate x B (push u (push T (V.env m)))
    (fun z => ∃ a, Round V (z 0) (z 2) (z 3) (z 4) a ∧ z 1 = V.ordered a (z 4))
    (by repeat' first | apply dRound | apply D.some | apply D.both | apply D.orderedEq)
  obtain ⟨L,mL,sel⟩ := select hR (by
    intro F _
    obtain ⟨a,ra⟩ := round_exists F u T mm mp
    exact ⟨_,(hB _).mpr ⟨a,m,ra.1,(singleton_iff V.laws _ _).mpr rfl,rfl⟩,a,ra,rfl⟩)
  refine ⟨L,B,mL,finite_prod (finite_num V mm) (fin_single V _) hB,?_,?_⟩
  · intro F hF
    obtain ⟨a,ra,eq⟩ := sel _ hF
    exact ⟨a,ra,eq,V.omega_ord.1 _ mm _ ra.1,mm,
      fun h => V.laws.empty_spec _ (h ▸ mp),eq⟩
  intro F Z hF hZ agree
  obtain ⟨a,ra,ea⟩ := sel _ hF
  obtain ⟨z,rz,ez⟩ := sel _ hZ
  have eq := round_unique mm (change_bits ra agree) rz
  subst z
  exact ea.trans ez.symm

def Eval (V : ZFCModel.{0}) (F d U H W : V.obj) :=
  (∃ B, V.Map W V.omega B) ∧ ∀ n, V.mem n V.omega →
    ∃ a, Round V F (V.app U n) (V.app H n) (V.app d n) a ∧
      V.app W n = V.ordered a (V.app d n) ∧ Ratio V.toSets (V.app W n) a (V.app d n)

theorem eval_exists (F : V.obj) (md : V.Map d V.omega V.omega)
    (pos : ∀ n, V.mem n V.omega → V.mem V.empty (V.app d n))
    (mU : V.Map U V.omega u) (mH : V.Map H V.omega h) :
    ∃ W, Eval V F d U H W := by
  obtain ⟨B,hB⟩ := V.cartesian V.omega V.omega
  obtain ⟨R,hR⟩ := V.relate V.omega B (push F (push d (push U (V.env H))))
    (fun z => ∃ a m u t, V.atPair (z 3) (z 0) m ∧ V.atPair (z 4) (z 0) u ∧
      V.atPair (z 5) (z 0) t ∧ Round V (z 2) u t m a ∧ z 1 = V.ordered a m)
    (by repeat' first | apply dRound | apply D.some | apply D.both | apply D.atPair | apply D.orderedEq)
  obtain ⟨W,mW,sel⟩ := select hR (by
    intro n hn
    have mn := (md.2 _ hn).1
    obtain ⟨a,ra⟩ := round_exists F (V.app U n) (V.app H n) mn (pos _ hn)
    exact ⟨_,(hB _).mpr ⟨a,_,V.omega_ord.1 _ mn _ ra.1,mn,rfl⟩,
      a,_,_,_,(md.2 _ hn).2,(mU.2 _ hn).2,(mH.2 _ hn).2,ra,rfl⟩)
  refine ⟨W,⟨_,mW⟩,?_⟩
  intro n hn
  obtain ⟨a,m,v,t,dm,uv,ht,ra,eq⟩ := sel n hn
  have e1 : V.app d n = m := map_at md dm
  have e2 : V.app U n = v := map_at mU uv
  have e3 : V.app H n = t := map_at mH ht
  subst m v t
  have mn := (md.2 _ hn).1
  exact ⟨a,ra,eq,V.omega_ord.1 _ mn _ ra.1,mn,
    fun h => V.laws.empty_spec _ (h ▸ pos _ hn),eq⟩

end
end IU11122
