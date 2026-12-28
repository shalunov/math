import IU13BNativeMSOrdinalFactorCoherence
import IU13BNativeLevyOrdinalBound
import IU13BNativeMSStageCode

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom IU13B1.NativeProjection
namespace IU13B1.Large
variable {M : ZFCModel.{0}}

/-- One true model set of all internal finite ordinal words, with an
actual size bound. This is a bound on all internal finite lengths,
including nonstandard lengths, not an external count of standard words. -/
theorem native_all_finite_ordinal_words_at_most {κ F : M.obj}
    (o : M.Ordinal κ) (inf : M.InfiniteCard κ) (wκ : M.mem M.omega κ)
    (f : ∀ g, M.mem g F ↔ ∃ n, M.mem n M.omega ∧ M.Map g n κ) :
    M.AtMost F κ := by
  obtain ⟨R,r⟩ := M.relate M.omega F (M.env κ)
    (fun s => M.Map (s 1) (s 0) (s 2)) (by sets16410)
  change M.Rel M.omega F R (fun n g => M.Map g n κ) at r
  refine cover_bound (r := R) inf (sub_bound (o.1 _ wκ)) ?_ ?_
  · intro g gF
    obtain ⟨n,nw,gm⟩ := (f _).mp gF
    exact ⟨n,nw,(r.2 _ _ nw gF).mpr gm⟩
  · intro n nw T t
    apply small_ordinal_level M inf (o.1 _ wκ _ M.laws.infinity.1.1) n nw
    intro x
    rw [t]
    exact ⟨fun ⟨xF,z⟩ => (r.2 _ _ nw xF).mp z,fun xm =>
      let xF := (f _).mpr ⟨n,nw,xm⟩
      ⟨xF,(r.2 _ _ nw xF).mpr xm⟩⟩

theorem native_actual_finite_ordinal_stock {κ : M.obj}
    (o : M.Ordinal κ) (inf : M.InfiniteCard κ) (wκ : M.mem M.omega κ) :
    ∃ F, M.AtMost F κ ∧ ∀ g, M.mem g F ↔ ∃ n, M.mem n M.omega ∧ M.Map g n κ := by
  obtain ⟨P,p⟩ := M.cartesian M.omega κ
  obtain ⟨F,f⟩ := M.cut (M.power P) (push M.omega (M.env κ))
    (fun s => ∃ n, M.mem n (s 1) ∧ M.Map (s 0) n (s 2)) (by sets16410)
  change ∀ g, M.mem g F ↔ M.mem g (M.power P) ∧
    ∃ n, M.mem n M.omega ∧ M.Map g n κ at f
  have spec (g : M.obj) : M.mem g F ↔ ∃ n, M.mem n M.omega ∧ M.Map g n κ := by
    rw [f]
    refine ⟨And.right,fun ⟨n,nw,m⟩ => ⟨(M.laws.power_spec _ _).mpr ?_,n,nw,m⟩⟩
    intro z zg
    obtain ⟨i,ii,rfl⟩ := m.1 _ zg
    exact (p _).mpr ⟨i,_,M.omega_ord.1 _ nw _ ii,(m.2 _ ii).1,rfl⟩
  exact ⟨F,native_all_finite_ordinal_words_at_most o inf wκ spec,spec⟩

/-- All labels on the original internally finite sorted carrier have
actual size at most the original ordinal. This is a literal counting
bound on the whole label stock of a sorted stage. -/
theorem native_sorted_label_stock_at_most {κ J i A B X Y p ν : M.obj}
    (o : M.Ordinal κ) (inf : M.InfiniteCard κ) (wκ : M.mem M.omega κ)
    (iw : M.mem i M.omega)
    (stage : SortedLabelStage M κ J i A B X Y p ν) :
    M.AtMost Y κ := by
  obtain ⟨f,fm,fi,fo,_,_⟩ := stage.sort
  obtain ⟨R,r⟩ := M.relate i A (M.env f)
    (fun s => M.atPair (s 2) (s 1) (s 0)) (by sets16410)
  change M.Rel i A R (fun x y => M.atPair f y x) at r
  obtain ⟨hm,hr⟩ := r.map (by
    intro x xi
    obtain ⟨a,aA,ax⟩ := fo _ xi
    refine ⟨a,aA,ax ▸ (fm.2 _ aA).2,?_⟩
    intro b bA bx
    exact fi b a bA aA ((map_at fm bx).trans ax.symm))
  have inv a (aA : M.mem a A) : M.app R (M.app f a) = a := by
    have q := hr _ (fm.2 _ aA).1
    exact fi _ _ (hm.2 _ (fm.2 _ aA).1).1 aA (map_at fm q)
  obtain ⟨D,d⟩ := M.relate Y X (push A (M.env f))
    (fun s => DefWordRead M (s 2) (s 3) (s 1) (s 0))
    (by unfold DefWordRead; sets16410)
  change M.Rel Y X D (fun y x => DefWordRead M A f x y) at d
  have inj : M.AtMost Y X := by
    apply disjoint_codes d
    · intro y yY
      have ym := (stage.labels _).mp yY
      obtain ⟨x,xm,v⟩ := internal_map_compose hm ym
      have yy (a : M.obj) (aA : M.mem a A) : M.app y a = M.app x (M.app f a) :=
        (congrArg (M.app y) (inv _ aA)).symm.trans (v _ (fm.2 _ aA).1).symm
      exact ⟨x,(stage.words _).mpr xm,(def_word_read_iff fm xm ym).mpr yy⟩
    · intro y z x yY zY xX yr zr
      have ym := (stage.labels _).mp yY
      have zm := (stage.labels _).mp zY
      have xm := (stage.words _).mp xX
      apply model_word_eq_of_eval ym zm
      intro a aA
      exact ((def_word_read_iff fm xm ym).mp yr _ aA).trans
        (((def_word_read_iff fm xm zm).mp zr _ aA).symm)
  exact IU16410.ZFCModel.trans inj (small_ordinal_level M inf (o.1 _ wκ _ M.laws.infinity.1.1) i iw _ stage.words)

end IU13B1.Large
