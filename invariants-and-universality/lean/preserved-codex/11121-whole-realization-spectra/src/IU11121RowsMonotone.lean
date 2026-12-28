import IU11121RowsRealizes
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


def Descending (V : ZFCModel.{0}) (f : V.obj) :=
  ∀ n, V.mem n V.omega → V.sub (V.app f (V.succ n)) (V.app f n)

def Infimum (V : ZFCModel.{0}) (f a : V.obj) :=
  ∀ z, V.mem z a ↔ ∀ n, V.mem n V.omega → V.mem z (V.app f n)

def MonotoneFamily (V : ZFCModel.{0}) (b d : V.obj) :=
  V.sub d b ∧ ∀ f, V.Map f V.omega d →
    (∀ a, Inc V.toSets f → UnionSeq V.toSets f a → V.mem a d) ∧
    (∀ a, Descending V f → Infimum V f a → V.mem a d)

def Ladder (V : ZFCModel.{0}) (ω b d : V.obj) :=
  V.sub d b ∧ ∀ f, V.Map f ω d →
    (∀ a, (∀ n k x y, V.mem n ω → k = V.succ n → V.atPair f n x → V.atPair f k y → V.sub x y) →
      (∀ z, V.mem z a ↔ ∃ n e, V.mem n ω ∧ V.atPair f n e ∧ V.mem z e) → V.mem a d) ∧
    (∀ a, (∀ n k x y, V.mem n ω → k = V.succ n → V.atPair f n x → V.atPair f k y → V.sub y x) →
      (∀ z, V.mem z a ↔ ∀ n e, V.mem n ω → V.atPair f n e → V.mem z e) → V.mem a d)

theorem ladder_iff : Ladder V V.omega b d ↔ MonotoneFamily V b d := by
  unfold Ladder MonotoneFamily
  refine and_congr Iff.rfl (forall_congr' fun f => imp_congr_right fun mf =>
    and_congr (forall_congr' fun a => imp_congr ?_ (imp_congr_left ?_))
      (forall_congr' fun a => imp_congr ?_ (imp_congr_left ?_)))
  · constructor
    · exact fun h n mn => h n _ _ _ mn rfl (mf.2 _ mn).2 (mf.2 _ (V.laws.infinity.1.2 _ mn)).2
    rintro inc n _ x y mn rfl nx ky
    rw [← map_at mf nx,← map_at mf ky]
    exact inc _ mn
  · refine forall_congr' fun z => iff_congr Iff.rfl ?_
    exact ⟨fun ⟨n,_,m,h,z⟩ => ⟨n,m,(map_at mf h).symm ▸ z⟩,
      fun ⟨n,m,z⟩ => ⟨n,_,m,(mf.2 _ m).2,z⟩⟩
  · constructor
    · exact fun h n mn => h n _ _ _ mn rfl (mf.2 _ mn).2 (mf.2 _ (V.laws.infinity.1.2 _ mn)).2
    rintro inc n _ x y mn rfl nx ky
    rw [← map_at mf nx,← map_at mf ky]
    exact inc _ mn
  refine forall_congr' fun z => iff_congr Iff.rfl ?_
  exact ⟨fun h _ m => h _ _ m (mf.2 _ m).2,fun h n _ m e => map_at mf e ▸ h n m⟩

theorem codomain (mf : V.Map f i b) (sub : V.sub b c) : V.Map f i c :=
  ⟨mf.1,fun _ mn => ⟨sub _ (mf.2 _ mn).1,(mf.2 _ mn).2⟩⟩

theorem dual_sequence (sig : Sigma V.toSets i b) (mf : V.Map f V.omega b) :
    ∃ g, V.Map g V.omega b ∧
      (∀ n, V.mem n V.omega → Diff V.toSets i (V.app f n) (V.app g n)) ∧
      (Inc V.toSets f → Descending V g) ∧ (Descending V f → Inc V.toSets g) ∧
      (∀ a t, Diff V.toSets i a t → UnionSeq V.toSets f a → Infimum V g t) ∧
      (∀ a t, Diff V.toSets i a t → Infimum V f a → UnionSeq V.toSets g t) := by
  obtain ⟨T,hT⟩ := V.relate V.omega b (push f (V.env i))
    (fun z => ∃ a, V.atPair (z 2) (z 0) a ∧ Diff V.toSets (z 3) a (z 1)) (by unfold Diff;sets16410)
  obtain ⟨g,mg,ev⟩ := select hT (by
    intro n mn
    obtain ⟨t,dt⟩ := difference V.laws i (V.app f n)
    exact ⟨_,sig.2.2.1 _ _ _ sig.2.1 (mf.2 _ mn).1 dt,_,(mf.2 _ mn).2,dt⟩)
  have read (n) (mn : V.mem n V.omega) : Diff V.toSets i (V.app f n) (V.app g n) := by
    obtain ⟨a,h,k⟩ := ev _ mn
    change V.atPair f n a at h
    rw [map_at mf h]
    exact k
  refine ⟨_,mg,read,?_,?_,?_,?_⟩
  · intro inc n mn z mz
    obtain ⟨m,h⟩ := (read _ (V.laws.infinity.1.2 _ mn) _).mp mz
    exact (read _ mn _).mpr ⟨m,fun hit => h (inc _ mn _ hit)⟩
  · intro dec n mn z mz
    obtain ⟨m,h⟩ := (read _ mn _).mp mz
    exact (read _ (V.laws.infinity.1.2 _ mn) _).mpr ⟨m,fun hit => h (dec _ mn _ hit)⟩
  · intro a t dif un z
    rw [dif,un]
    exact ⟨fun ⟨m,h⟩ n mn => (read _ mn _).mpr ⟨m,fun k => h ⟨_,mn,k⟩⟩,
      fun h => ⟨((read _ V.laws.infinity.1.1 _).mp (h _ V.laws.infinity.1.1)).1,
        fun ⟨n,mn,k⟩ => ((read _ mn _).mp (h _ mn)).2 k⟩⟩
  intro a t dif inf z
  rw [dif,inf]
  constructor
  · rintro ⟨m,no⟩
    obtain ⟨n,mn,bad⟩ := not_forall.mp no |>.imp fun _ => not_imp.mp
    exact ⟨_,mn,(read _ mn _).mpr ⟨m,bad⟩⟩
  rintro ⟨n,mn,h⟩
  obtain ⟨m,no⟩ := (read _ mn _).mp h
  exact ⟨m,fun k => no (k _ mn)⟩

theorem double_diff (sub : V.sub a i) (dif : Diff V.toSets i a d) :
    Diff V.toSets i d a := by
  intro z
  rw [dif]
  have := sub z
  tauto

theorem event_subset (sig : Sigma V.toSets i b) (ma : V.mem a b) : V.sub a i :=
  (V.laws.power_spec _ _).mp (sig.1 _ ma)

theorem infimum_event (sig : Sigma V.toSets i b)
    (mf : V.Map f V.omega b) (inf : Infimum V f a) : V.mem a b := by
  have sub : V.sub a i := fun _ m => event_subset sig (mf.2 _ V.laws.infinity.1.1).1 _
    ((inf _).mp m _ V.laws.infinity.1.1)
  obtain ⟨g,mg,_,_,_,_,h⟩ := dual_sequence sig mf
  obtain ⟨t,dif⟩ := difference V.laws i a
  exact sig.2.2.1 _ _ _ sig.2.1 (sig.2.2.2 _ _ mg (h _ _ dif inf)) (double_diff sub dif)

theorem least_chain (sig : Sigma V.toSets i b) (sb : V.sub s b) :
    ∃ d, MonotoneFamily V b d ∧ V.sub s d ∧
      ∀ t, MonotoneFamily V b t → V.sub s t → V.sub d t := by
  obtain ⟨d,hd⟩ := V.cut b (push V.omega (push b (V.env s)))
    (fun z => ∀ t, Ladder V (z 1) (z 2) t → V.sub (z 3) t → V.mem (z 0) t)
    (by unfold Ladder;sets16410)
  have read (a) : V.mem a d ↔ V.mem a b ∧ ∀ t, MonotoneFamily V b t → V.sub s t → V.mem a t :=
    (hd _).trans (and_congr Iff.rfl (forall_congr' fun _ => imp_congr_left ladder_iff))
  have db : V.sub d b := fun _ m => ((read _).mp m).1
  have dt (t) (ht : MonotoneFamily V b t) (st : V.sub s t) : V.sub d t :=
    fun _ m => ((read _).mp m).2 t ht st
  refine ⟨d,⟨db,?_⟩,fun a m => (read _).mpr ⟨sb a m,fun _ _ sub => sub _ m⟩,dt⟩
  intro f mf
  constructor
  · intro a inc un
    exact (read _).mpr ⟨sig.2.2.2 _ _ (codomain mf db) un,fun t h st =>
      (h.2 f (codomain mf (dt _ h st))).1 a inc un⟩
  intro a dec inf
  exact (read _).mpr ⟨infimum_event sig (codomain mf db) inf,fun t h st =>
    (h.2 f (codomain mf (dt _ h st))).2 a dec inf⟩

end
end IU11121.Spectra.FreshRows
