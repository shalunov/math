import IU11121RowsSampler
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


theorem mesh_gap (ca : Cut V.toSets a) (cb : Cut V.toSets b) (cd : Cut V.toSets d)
    (cx : Cut V.toSets x) (cy : Cut V.toSets y) (cz : Cut V.toSets z)
    (ab : Add V.toSets a b d) (xy : Add V.toSets x y z) (hm : 0 < M)
    (one : idx V a M = idx V x M) (both : idx V d M = idx V z M) :
    idx V b M ≤ idx V y M + (2+1) := by
  have h := (sum_grid ca cb cd ab hm).1
  rw [one,both] at h
  apply le_of_not_gt
  intro bad
  have bound : idx V x M + idx V b M ≤ idx V x M + (idx V y M + (2+1)) := calc
    _ ≤ idx V z M + 1 := h
    _ ≤ idx V x M + idx V y M + 2 + 1 := add_le_add_left (sum_grid cx cy cz xy hm).2 _
    _ = _ := by rw [add_assoc (idx V x M + idx V y M),add_assoc]
  exact (plus_strict bad _).not_ge bound

theorem mesh_witness (ca : Cut V.toSets a) (cb : Cut V.toSets b) (cd : Cut V.toSets d)
    (ab : Add V.toSets a b d) (hit : V.mem q b) :
    ∃ m : N V, 0 < m ∧ ∀ x y z, Cut V.toSets x → Cut V.toSets y → Cut V.toSets z →
      Add V.toSets x y z → idx V a m = idx V x m → idx V d m = idx V z m → V.mem q y := by
  obtain ⟨α,β,ha,hb,rfl⟩ := read_pos (cb.2.1 _ hit).1
  by_contra bad
  push Not at bad
  choose X Y Z spec using bad
  let P : N V → N V := fun m => if h : 0 < m then idx V (Y m h) m else 0
  obtain ⟨m,hm,lt⟩ := reflects_grid cb hit hb P (2+1) (by
    intro m hm
    obtain ⟨cx,cy,cz,xy,one,both,_⟩ := spec m hm
    rw [show P m = _ from dite_eq_left hm]
    exact mesh_gap ca cb cd cx cy cz ab xy hm one both)
  obtain ⟨_,cy,_,_,_,_,no⟩ := spec m hm
  rw [show P m = _ from dite_eq_left hm] at lt
  exact no (fraction_lower cy ha hb hm lt)

theorem union_index {P : V.obj → V.obj → Prop}
    (sig : Sigma V.toSets i b) (sm : V.AtMost J V.omega)
    (rel : V.Rel J b r P)
    (unique : ∀ j s t, V.mem j J → P j s → P j t → s = t)
    (cover : ∀ x, V.mem x a ↔ ∃ j s, V.mem j J ∧ V.mem s b ∧ P j s ∧ V.mem x s) :
    V.mem a b := by
  obtain ⟨T,hT⟩ := V.cut b (push J (V.env r))
    (fun s => ∃ j, V.mem j (s 1) ∧ V.atPair (s 2) j (s 0)) (by sets16410)
  have sub : V.sub T b := fun _ m => ((hT _).mp m).1
  obtain ⟨u,hu⟩ := V.relate T J (V.env r) (fun s => V.atPair (s 2) (s 1) (s 0)) (by sets16410)
  have le := ZFCModel.trans (disjoint_codes hu (fun _ m => ((hT _).mp m).2)
    (fun s t j ms mt mj h k => unique j s t mj ((rel.2 _ _ mj (sub _ ms)).mp h)
      ((rel.2 _ _ mj (sub _ mt)).mp k))) sm
  by_cases ne : ∃ t, V.mem t T
  · obtain ⟨f,mf,onto⟩ := onto_of_small le ne
    apply sig.2.2.2 f _ ⟨mf.1,fun _ m => ⟨sub _ (mf.2 _ m).1,(mf.2 _ m).2⟩⟩
    intro x
    rw [cover]
    constructor
    · rintro ⟨j,s,mj,ms,h,hit⟩
      obtain ⟨n,mn,rfl⟩ := onto s ((hT _).mpr ⟨ms,j,mj,(rel.2 _ _ mj ms).mpr h⟩)
      exact ⟨_,mn,hit⟩
    rintro ⟨n,mn,hit⟩
    obtain ⟨m,j,mj,h⟩ := (hT _).mp (mf.2 _ mn).1
    exact ⟨_,_,mj,m,(rel.2 _ _ mj m).mp h,hit⟩
  have eq : a = V.empty := by
    apply V.laws.ext
    intro z
    rw [cover]
    exact iff_of_false (fun ⟨j,s,mj,ms,h,_⟩ =>
      ne ⟨s,(hT _).mpr ⟨ms,j,mj,(rel.2 _ _ mj ms).mpr h⟩⟩) (V.laws.empty_spec _)
  exact eq.symm ▸ sigma_empty sig

end
end IU11121.Spectra.FreshRows
