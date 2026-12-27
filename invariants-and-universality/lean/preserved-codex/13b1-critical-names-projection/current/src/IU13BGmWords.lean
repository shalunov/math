import IU13BGmReceiver
import UnionBound16410
import OmegaCard16410

/-! Indexing all finite natural-number words, including nonstandard
lengths of M. The countability proof uses M's internal induction. -/
namespace IU13B.ModelBT.Wadge
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}}
variable {S H U V i n m x e u v x' e' u' v' : M.obj}
variable {f g a b c F : M.obj}

theorem restrict_map (h : M.Map f a b) (s : M.sub c a) :
    ∃ g, M.Map g c b ∧ M.sub g f := by
  obtain ⟨g,t⟩ := M.relate c b (M.env f)
    (fun s => M.atPair (s 2) (s 0) (s 1)) (by int16410)
  change M.Rel c b g (M.atPair f) at t
  obtain ⟨m,q⟩ := t.map (fun i hi => ⟨_,(h.2 _ (s i hi)).1,(h.2 _ (s i hi)).2,
    fun _ _ d => (map_at h d).symm⟩)
  refine ⟨g,m,?_⟩
  intro j hj
  obtain ⟨i,hi,rfl⟩ := m.1 _ hj
  exact q _ hi

theorem map_eq (h : M.Map f a b) (k : M.Map g a b)
    (p : ∀ i, M.mem i a → M.app f i = M.app g i) : f = g := by
  apply M.laws.ext
  intro j
  constructor
  · intro hj
    obtain ⟨i,hi,rfl⟩ := h.1 _ hj
    rw [p _ hi]
    exact (k.2 _ hi).2
  · intro hj
    obtain ⟨i,hi,rfl⟩ := k.1 _ hj
    rw [← p _ hi]
    exact (h.2 _ hi).2

theorem small_level (M : ZFCModel.{u}) :
    ∀ n, M.mem n M.omega → ∀ F, (∀ f, M.mem f F ↔ M.Map f n M.omega) → M.AtMost F M.omega := by
  refine M.induct (M.env M.omega) (fun s => ∀ F,
    (∀ f, M.mem f F ↔ M.Map f (s 0) (s 1)) → M.AtMost F (s 1)) (by sets16410) ?_ ?_
  · intro F z
    obtain ⟨r,t⟩ := M.relate F M.omega (M.env M.omega) (fun s => s 0 = s 0) (by int16410)
    refine disjoint_codes t (fun _ _ => ⟨_,M.laws.infinity.1.1,rfl⟩) ?_
    intro f g _ hf hg _ _ _
    exact map_eq ((z _).mp hf) ((z _).mp hg) (fun _ q => (M.laws.empty_spec _ q).elim)
  · intro n _ ih F z
    change ∀ f, M.mem f F ↔ M.Map f (M.succ n) M.omega at z
    obtain ⟨B,p⟩ := M.map_space n M.omega
    obtain ⟨r,t⟩ := M.relate B F (M.env M.omega) (fun s => M.sub (s 0) (s 1)) (by sets16410)
    change M.Rel B F r M.sub at t
    refine cover_bound (M := M) (r := r) ⟨M.omega_card,.inl rfl⟩ (ih B p) ?_ ?_
    · intro f hf
      obtain ⟨g,m,h⟩ := restrict_map ((z _).mp hf)
        (show M.sub n (M.succ n) from fun _ e => (M.mem_succ _ _).mpr (.inl e))
      exact ⟨g,(p _).mpr m,(t.2 _ _ ((p _).mpr m) hf).mpr h⟩
    · intro g hg C q
      obtain ⟨R,l⟩ := M.relate C M.omega (M.env n)
        (fun s => M.atPair (s 0) (s 2) (s 1)) (by int16410)
      have hn := (M.mem_succ n n).mpr (.inr rfl)
      apply disjoint_codes l
      · intro f hf
        exact ⟨_,(((z _).mp ((q _).mp hf).1).2 n hn).1,(((z _).mp ((q _).mp hf).1).2 n hn).2⟩
      · intro f u y hf hu _ a b
        obtain ⟨h,s⟩ := (q _).mp hf
        obtain ⟨k,d⟩ := (q _).mp hu
        have m := (z _).mp h
        have l := (z _).mp k
        apply map_eq m l
        intro i hi
        rcases (M.mem_succ _ _).mp hi with e|rfl
        · have w := (((p _).mp hg).2 i e).2
          exact (map_at m (((t.2 _ _ hg h).mp s) _ w)).trans
            (map_at l (((t.2 _ _ hg k).mp d) _ w)).symm
        · exact (map_at m a).trans (map_at l b).symm

def words (M : ZFCModel.{u}) (F : M.obj) :=
  ∀ f, M.mem f F ↔ ∃ n, M.mem n M.omega ∧ M.Map f n M.omega

theorem count_words (M : ZFCModel.{u}) : ∃ F, words M F ∧ M.AtMost F M.omega := by
  obtain ⟨P,z⟩ := M.cartesian M.omega M.omega
  obtain ⟨F,r⟩ := M.cut (M.power P) (M.env M.omega)
    (fun s => ∃ n, M.mem n (s 1) ∧ M.Map (s 0) n (s 1)) (by sets16410)
  have w : words M F := by
    intro f
    refine ⟨fun h => ((r _).mp h).2,fun h => (r _).mpr ⟨(M.laws.power_spec _ _).mpr ?_,h⟩⟩
    obtain ⟨n,hn,k⟩ := h
    intro t ht
    obtain ⟨i,hi,q⟩ := k.1 _ ht
    exact (z _).mpr ⟨i,_,M.omega_ord.1 _ hn _ hi,(k.2 _ hi).1,q⟩
  obtain ⟨R,l⟩ := M.relate M.omega F (M.env M.omega)
    (fun s => M.Map (s 1) (s 0) (s 2)) (by sets16410)
  refine ⟨F,w,cover_bound (r := R) ⟨M.omega_card,.inl rfl⟩ (M.refl_bound M.omega) ?_ ?_⟩
  · intro f hf
    obtain ⟨n,hn,q⟩ := (w _).mp hf
    exact ⟨n,hn,(l.2 _ _ hn hf).mpr q⟩
  · intro n hn B k
    apply small_level M n hn
    intro f
    rw [k]
    constructor
    · exact fun ⟨h,t⟩ => (l.2 _ _ hn h).mp t
    · intro t
      have h := (w _).mpr ⟨n,hn,t⟩
      exact ⟨h,(l.2 _ _ hn h).mpr t⟩

end IU13B.ModelBT.Wadge
