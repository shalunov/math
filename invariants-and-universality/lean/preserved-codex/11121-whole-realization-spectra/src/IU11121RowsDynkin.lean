import IU11121RowsQuantile
import IU11122BorelRays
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


def Dynkin (V : ZFCModel.{0}) (i b d : V.obj) :=
  V.sub d b ∧ V.mem i d ∧
  (∀ a t u, V.mem a d → V.mem t d → V.sub t a → Diff V.toSets a t u → V.mem u d) ∧
    ∀ f a, V.Map f V.omega d → Inc V.toSets f → UnionSeq V.toSets f a → V.mem a d

def InsideDynkin (V : ZFCModel.{0}) (ω i b d : V.obj) :=
  V.sub d b ∧ V.mem i d ∧
  (∀ a t u, V.mem a d → V.mem t d → V.sub t a → Diff V.toSets a t u → V.mem u d) ∧
    ∀ f a, V.Map f ω d →
      (∀ n k x y, V.mem n ω → k = V.succ n → V.atPair f n x → V.atPair f k y → V.sub x y) →
      (∀ z, V.mem z a ↔ ∃ n e, V.mem n ω ∧ V.atPair f n e ∧ V.mem z e) → V.mem a d

theorem inside_dynkin : InsideDynkin V V.omega i b d ↔ Dynkin V i b d := by
  unfold InsideDynkin Dynkin
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun f =>
    forall_congr' fun a => imp_congr_right fun mf => imp_congr ?_ (imp_congr_left ?_))))
  · constructor
    · exact fun h n mn => h n _ _ _ mn rfl (mf.2 _ mn).2 (mf.2 _ (V.laws.infinity.1.2 _ mn)).2
    rintro inc n _ x y mn rfl nx ky
    rw [← map_at mf nx,← map_at mf ky]
    exact inc _ mn
  refine forall_congr' fun z => iff_congr Iff.rfl ?_
  exact ⟨fun ⟨n,_,m,h,z⟩ => ⟨n,m,(map_at mf h).symm ▸ z⟩,
    fun ⟨n,m,z⟩ => ⟨n,_,m,(mf.2 _ m).2,z⟩⟩

theorem least_dynkin (sig : Sigma V.toSets i b) (sb : V.sub s b) :
    ∃ d, Dynkin V i b d ∧ V.sub s d ∧
      ∀ t, Dynkin V i b t → V.sub s t → V.sub d t := by
  obtain ⟨d,hd⟩ := V.cut b (push V.omega (push i (push b (V.env s))))
    (fun z => ∀ t, InsideDynkin V (z 1) (z 2) (z 3) t → V.sub (z 4) t → V.mem (z 0) t)
    (by unfold InsideDynkin Diff; sets16410)
  have read (a) : V.mem a d ↔ V.mem a b ∧ ∀ t, Dynkin V i b t → V.sub s t → V.mem a t :=
    (hd _).trans (and_congr Iff.rfl (forall_congr' fun _ => imp_congr_left inside_dynkin))
  have db : V.sub d b := fun _ m => ((read _).mp m).1
  have dt (t) (ht : Dynkin V i b t) (st : V.sub s t) : V.sub d t :=
    fun _ m => ((read _).mp m).2 t ht st
  refine ⟨d,⟨db,(read _).mpr ⟨sig.2.1,fun _ h _ => h.2.1⟩,?_,?_⟩,
    fun a m => (read _).mpr ⟨sb a m,fun _ _ sub => sub _ m⟩,dt⟩
  · intro a t u ma mt sub dif
    exact (read _).mpr ⟨sig.2.2.1 _ _ _ (db _ ma) (db _ mt) dif,fun x h sx =>
      h.2.2.1 _ _ _ (dt _ h sx _ ma) (dt _ h sx _ mt) sub dif⟩
  intro f a mf inc un
  have lift (t) (sub : V.sub d t) : V.Map f V.omega t :=
    ⟨mf.1,fun n mn => ⟨sub _ (mf.2 _ mn).1,(mf.2 _ mn).2⟩⟩
  exact (read _).mpr ⟨sig.2.2.2 _ _ (lift _ db) un,fun t h st =>
    h.2.2.2 _ _ (lift _ (dt _ h st)) inc un⟩

end
end IU11121.Spectra.FreshRows
