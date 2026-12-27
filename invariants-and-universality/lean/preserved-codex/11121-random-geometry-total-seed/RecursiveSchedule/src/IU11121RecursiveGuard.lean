import IU11121RecursiveRectangle
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

def Clear (V : ZFCModel.{0}) (A t x : V.obj) :=
  ∀ n, V.mem n t → ¬ Below V A n x

def Peak (V : ZFCModel.{0}) (A t q : V.obj) :=
  ∀ z, V.mem z q ↔ ∃ n, V.mem n t ∧ V.atPair A n z

theorem peak (ra : Rays V i A) (bi : Interval V.toSets i)
    (fin : FiniteSubset V.toSets t V.omega) :
    ∃ q, (q = V.empty ∨ V.mem q i) ∧ Peak V A t q := by
  obtain ⟨H,hH⟩ := V.cut (V.power V.omega) (push A (push i (V.env V.empty)))
    (fun z => ∃ q, (q = z 3 ∨ V.mem q (z 2)) ∧ Peak V (z 1) (z 0) q)
    (by unfold Peak; sets16410)
  have rule (s) : V.mem s H ↔ V.sub s V.omega ∧
      ∃ q, (q = V.empty ∨ V.mem q i) ∧ Peak V A s q :=
    (hH _).trans (and_congr (V.laws.power_spec _ _) Iff.rfl)
  have nil (t) : V.sub V.empty t := fun _ h => (V.laws.empty_spec _ h).elim
  have emp : Peak V A V.empty V.empty :=
    fun _ => iff_of_false (V.laws.empty_spec _) (fun ⟨_,m,_⟩ => V.laws.empty_spec _ m)
  obtain ⟨_,_,int⟩ := bi
  have cut (q) (h : q = V.empty ∨ V.mem q i) : Cut V.toSets q :=
    h.elim (fun e => e.symm ▸ zero_cut V) (fun m => ((int _).mp m).1)
  refine ((rule _).mp (finite_induction H ((rule _).mpr ⟨nil _,_,.inl rfl,emp⟩) ?_ fin)).2
  intro s n fs hn _ hs
  obtain ⟨_,q,hq,pq⟩ := (rule _).mp hs
  obtain ⟨u,hu,row⟩ := ra _ hn
  have bound : V.sub (V.adjoin s n) V.omega := fun z m =>
    ((V.adjoin_iff _ _ _).mp m).elim (fs.1 z) (fun e => e.symm ▸ hn)
  have common (z) : (∃ l, V.mem l (V.adjoin s n) ∧ V.atPair A l z) ↔
      V.mem z q ∨ V.mem z u := by
    rw [pq,← row]
    simp only [V.adjoin_iff,or_and_right,exists_or,exists_eq_left]
  rcases cut_total (cut q hq) (cut u hu) with qu|uq
  · exact (rule _).mpr ⟨bound,u,hu,fun z => (or_iff_right_of_imp (qu z)).symm.trans (common z).symm⟩
  exact (rule _).mpr ⟨bound,q,hq,fun z => (or_iff_left_of_imp (uq z)).symm.trans (common z).symm⟩

theorem guard (lb : Leb V.toSets i b μ) (hq : q = V.empty ∨ V.mem q i)
    (pk : Peak V A t q) :
    ∃ a, V.mem a b ∧ (∀ x, V.mem x i → (V.mem x a ↔ Clear V A t x)) ∧
      Cut V.toSets q ∧ Add V.toSets q (V.app μ a) (V.app μ i) := by
  have eq (x) : Clear V A t x ↔ ¬ Lower V q x := by
    constructor
    · rintro h ⟨u,m,no⟩
      obtain ⟨n,hn,e⟩ := (pk _).mp m
      exact h n hn ⟨_,e,no⟩
    rintro h n hn ⟨u,e,no⟩
    exact h ⟨u,(pk _).mpr ⟨_,hn,e⟩,no⟩
  have full := lb.2.1.1.2.1
  rcases hq with rfl|m
  · exact ⟨i,full,fun x hx => (iff_of_true hx (fun ⟨_,h,_⟩ => V.laws.empty_spec _ h)).trans
      (eq x).symm,zero_cut V,.inl ⟨rfl,rfl⟩⟩
  obtain ⟨_,_,int⟩ := lb.1.1
  obtain ⟨e,ray⟩ := ray_at V i q
  obtain ⟨a,da⟩ := difference V.laws i e
  obtain ⟨ma,add⟩ := probability_diff lb.2.1 full (lb.1.2.2.1 _ ⟨_,m,ray⟩)
    (fun _ h => ((ray _).mp h).1) da
  rw [lb.2.2 _ _ m ray] at add
  refine ⟨a,ma,?_,((int _).mp m).1,add⟩
  intro x hx
  rw [eq,da,ray,and_iff_right hx,and_iff_right hx,
    cut_strict ((int _).mp hx).1 ((int _).mp m).1]
  rfl

end
end IU11121.Spectra.Recursive
