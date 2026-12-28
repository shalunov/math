import IU11121RowsLensPoint
import IU11121RowsSignedBorel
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


variable (P : Data V V.omega x b c f g) (rank : Ranks V x b g l)
include P rank

theorem side_buffer (ha : Recurrent V a) (hn : V.mem n V.omega)
    (hv : V.mem v V.two) (hw : V.mem w V.two) :
    ∃ d m, V.mem d x ∧ V.mem m V.omega ∧ V.sub (V.succ n) m ∧ SameBelow V a d m ∧
      V.atPair a m v ∧ V.atPair d m w ∧ V.app l d ≠ V.app l a := by
  have ax := (P.alg.1 _).mpr ha.1
  obtain ⟨m,hm,mn,am⟩ := ha.2 _ _ hv (V.laws.infinity.1.2 _ hn)
  have sub : V.sub (V.succ n) m := by
    rcases V.omega_ord.2.2 m (V.succ n) hm (V.laws.infinity.1.2 _ hn) with e|h|h
    · rw [e]; exact fun _ h => h
    · exact (mn h).elim
    exact (ord_mem V.omega_ord hm).1 _ h
  obtain ⟨t,pos,spec⟩ := window P ha.1 hm hw
  by_contra no
  apply pos.2
  apply rank_atomless P rank (rank_cut P rank ax) (rank_le_full P rank ax) pos.1
  exact fun r mr => by_contra fun ne => no ⟨r,m,P.sub pos.1 _ mr,hm,sub,(spec r mr).1,
    am ▸ (ha.1.2 _ hm).2,(spec r mr).2,ne⟩

theorem bit_near (ha : Recurrent V a) (hn : V.mem n V.omega) :
    ∃ q r, PosRat V.toSets q ∧ PosRat V.toSets r ∧ V.mem q (V.app l a) ∧ ¬ V.mem r (V.app l a) ∧
      ∀ z, V.mem z x → V.mem q (V.app l z) → ¬ V.mem r (V.app l z) →
        ∀ u, V.atPair a n u ↔ V.atPair z n u := by
  have ax := (P.alg.1 _).mpr ha.1
  have zero := (two_iff V.laws _).mpr (.inl rfl)
  have one := (two_iff V.laws _).mpr (.inr rfl)
  obtain ⟨d,m,md,mm,sd,ad,am,dm,nd⟩ := side_buffer P rank ha hn one zero
  obtain ⟨e,o,me,mo,se,ae,ao,eo,ne⟩ := side_buffer P rank ha hn zero one
  have ca := rank_cut P rank ax
  have cd := rank_cut P rank md
  have ce := rank_cut P rank me
  obtain ⟨q,qa,qd⟩ := (cut_strict cd ca).mp ⟨rank_mono P rank md ax
    ⟨m,mm,dm,am,fun i mi y => (ad i mi y).symm⟩,nd⟩
  obtain ⟨r,re,ra⟩ := (cut_strict ca ce).mp ⟨rank_mono P rank ax me ⟨o,mo,ao,eo,ae⟩,ne.symm⟩
  refine ⟨q,r,(ca.2.1 _ qa).1,(ce.2.1 _ re).1,qa,ra,?_⟩
  intro z mz qz rz u
  have dz := rank_lex_of_lt P rank md mz ((cut_strict cd (rank_cut P rank mz)).mpr ⟨_,qz,qd⟩)
  have ze := rank_lex_of_lt P rank mz me ((cut_strict (rank_cut P rank mz) ce).mpr ⟨_,re,rz⟩)
  have sn := (V.mem_succ n n).mpr (.inr rfl)
  obtain ⟨i,mi,fi⟩ := dz
  rcases V.omega_ord.2.2 i (V.succ n) mi (V.laws.infinity.1.2 _ hn) with he|hi|hi
  · exact (ad _ (sd _ sn) _).trans (fi.2.2 n (he.symm ▸ sn) _)
  · have sub : V.sub (V.succ i) (V.succ n) := by
      intro k hk
      rcases (V.mem_succ _ _).mp hk with h|rfl
      · exact (ord_mem V.omega_ord (V.laws.infinity.1.2 _ hn)).1 i hi _ h
      exact hi
    exact (lex_asym ((P.alg.1 _).mp mz) ((P.alg.1 _).mp me) ze
      ⟨i,mi,close_left fi (fun k mk y =>
        (ad _ (sd _ (sub _ mk)) y).symm.trans (ae _ (se _ (sub _ mk)) y))⟩).elim
  exact (ad _ (sd _ sn) _).trans (fi.2.2 n ((ord_mem V.omega_ord mi).1 _ hi _ sn) _)

end
end IU11121.Spectra.FreshRows
