import IU11121RowsRankCodes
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


theorem small_cup (sig : Sigma V.toSets S c) (sm : V.AtMost A V.omega)
    (mf : V.Map f A c) :
    ∃ t, V.mem t c ∧ ∀ y, V.mem y t ↔ ∃ a, V.mem a A ∧ V.mem y (V.app f a) := by
  by_cases ne : ∃ a, V.mem a A
  case neg =>
    exact ⟨_,sigma_empty sig,fun y => iff_of_false (V.laws.empty_spec _) (fun ⟨a,m,_⟩ => ne ⟨a,m⟩)⟩
  obtain ⟨g,mg,og⟩ := onto_of_small sm ne
  obtain ⟨T,hT⟩ := V.relate V.omega c (push g (V.env f))
    (fun z => ∃ t, V.atPair (z 2) (z 0) t ∧ V.atPair (z 3) t (z 1)) (by sets16410)
  obtain ⟨h,mh,ev⟩ := select hT (by
    intro n mn
    exact ⟨_,(mf.2 _ (mg.2 _ mn).1).1,_,(mg.2 _ mn).2,(mf.2 _ (mg.2 _ mn).1).2⟩)
  have eq (n) (mn : V.mem n V.omega) : V.app h n = V.app f (V.app g n) := by
    obtain ⟨a,r,s⟩ := ev n mn
    change V.atPair g n a at r
    rw [map_at mg r]
    exact (map_at mf s).symm
  obtain ⟨t,mt,un⟩ := union_event sig mh
  refine ⟨_,mt,fun y => (un _).trans ?_⟩
  constructor
  · rintro ⟨n,mn,m⟩
    rw [eq _ mn] at m
    exact ⟨_,(mg.2 _ mn).1,m⟩
  rintro ⟨a,ma,m⟩
  obtain ⟨n,mn,rfl⟩ := og _ ma
  exact ⟨_,mn,by rw [eq _ mn];exact m⟩

def RankBand (V : ZFCModel.{0}) (F z n a t : V.obj) :=
  ∀ d y f r, V.atPair z d y → V.atPair F d f → V.atPair f n r →
    (V.mem y t ↔ V.mem r a)

theorem rank_band_iff (codes : OrderCodes V S c z F J) (mn : V.mem n V.omega) :
    RankBand V F z n a t ↔ ∀ d, V.mem d V.omegaOne →
      (V.mem (V.app z d) t ↔ V.mem (V.app (V.app F d) n) a) := by
  refine ⟨fun h d md => h _ _ _ _ (codes.2.1.2 _ md).2 (codes.1.1.2 _ md).2
    (((codes.1.2 _ md).1.2 _ mn).2),?_⟩
  intro h d y f r yd fd rf
  have md := (pair_domain codes.2.1 yd).1
  rw [← map_at codes.1.1 fd] at rf
  rw [← map_at codes.2.1 yd,← map_at (codes.1.2 _ md).1 rf]
  exact h _ md

theorem rank_step (sig : Sigma V.toSets S c) (codes : OrderCodes V S c z F J)
    (ma : V.mem a V.omegaOne) (mn : V.mem n V.omega)
    (ih : ∀ m, V.mem m V.omega → ∃ t, V.mem t c ∧ RankBand V F z m a t) :
    ∃ t, V.mem t c ∧ RankBand V F z n (V.succ a) t := by
  obtain ⟨R,hR⟩ := V.relate V.omega c (push F (push z (push n (V.env a))))
    (fun s => ∀ d y f r q, V.atPair (s 3) d y → V.atPair (s 2) d f →
      V.atPair f (s 0) r → V.atPair f (s 4) q →
      (V.mem y (s 1) ↔ V.mem r q ∧ ¬ V.mem r (s 5))) (by int16410)
  obtain ⟨g,mg,ev⟩ := select hR (by
    intro m mm
    obtain ⟨t,mt,ht⟩ := ih m mm
    obtain ⟨e,me,he⟩ := codes.2.2 m n mm mn
    obtain ⟨l,dl⟩ := difference V.laws e t
    refine ⟨_,sig.2.2.1 _ _ _ me mt dl,?_⟩
    intro d y f r q yd fd rf qf
    have md := (pair_domain codes.2.1 yd).1
    have mf := (codes.1.2 _ md).1
    have hit := he _ md
    rw [map_at codes.2.1 yd,map_at codes.1.1 fd] at hit
    rw [map_at codes.1.1 fd] at mf
    change V.atPair f m r at rf
    change V.atPair f n q at qf
    rw [map_at mf rf,map_at mf qf] at hit
    exact (dl y).trans (and_congr hit (not_congr (ht _ _ _ _ yd fd rf))))
  obtain ⟨u,mu,un⟩ := union_event sig mg
  obtain ⟨t,dt⟩ := difference V.laws S u
  refine ⟨_,sig.2.2.1 _ _ _ sig.2.1 mu dt,(rank_band_iff codes mn).mpr ?_⟩
  intro d md
  have mf := (codes.1.2 _ md).1
  have rd (m) (mm : V.mem m V.omega) :
      V.mem (V.app z d) (V.app g m) ↔ V.mem (V.app (V.app F d) m) (V.app (V.app F d) n) ∧
        ¬ V.mem (V.app (V.app F d) m) a :=
    ev m mm _ _ _ _ _ (codes.2.1.2 _ md).2 (codes.1.1.2 _ md).2 (mf.2 _ mm).2 (mf.2 _ mn).2
  rw [dt,un,and_iff_right (codes.2.1.2 _ md).1,V.mem_succ]
  constructor
  · intro no
    rcases (one_ord V).2.2 _ _ (first_ranks codes.1 md mn) ma with eq|lt|gt
    · exact .inr eq
    · exact .inl lt
    have sub := (one_ord V).2.1 _ (next_countable md) _ (mf.2 _ mn).1
    obtain ⟨m,mm,eq⟩ := (codes.1.2 _ md).2 _ (sub _ gt)
    exact (no ⟨_,mm,(rd _ mm).mpr (by rw [eq];exact ⟨gt,not_self V _⟩)⟩).elim
  rintro h ⟨m,mm,mhit⟩
  obtain ⟨lt,no⟩ := (rd _ mm).mp mhit
  exact no (h.elim (fun l => (one_ord V).2.1 _ ma _ l _ lt) fun eq => eq ▸ lt)

end
end IU11121.Spectra.FreshRows
