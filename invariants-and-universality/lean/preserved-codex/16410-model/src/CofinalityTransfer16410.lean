import OldOrdinals16410

/-! Reflection and transport of internal cofinal maps, including empty
ordinals and successor ordinals. -/
set_option autoImplicit false
set_option warningAsError true
namespace IU16410
open ZFCModel
universe u

def ZFCModel.CofMap (M : ZFCModel.{u}) (a k : M.obj) :=
  ∃ f, M.Map f a k ∧ ∀ x, M.mem x k →
    ∃ i, M.mem i a ∧ (x = M.app f i ∨ M.mem x (M.app f i))

theorem ZFCModel.trans_le {M : ZFCModel.{u}} {x y z k : M.obj} (hk : M.Ordinal k)
    (hz : M.mem z k) (u : x = y ∨ M.mem x y) (v : y = z ∨ M.mem y z) :
    x = z ∨ M.mem x z := by
  rcases v with rfl|v
  · exact u
  rcases u with rfl|u
  · exact .inr v
  exact .inr (hk.2.1 _ hz _ v _ u)

theorem ZFCModel.finite_upper {M : ZFCModel.{u}} {a k f x : M.obj}
    (ha : M.mem a M.omega) (hk : M.Ordinal k) (hx : M.mem x k) (hf : M.Map f a k) :
    ∃ y, M.mem y k ∧ ∀ i, M.mem i a → M.app f i = y ∨ M.mem (M.app f i) y := by
  let Q := fun n => M.sub n a → ∃ y, M.mem y k ∧ ∀ i z, M.mem i n →
    M.atPair f i z → z = y ∨ M.mem z y
  have hold : ∀ n, M.mem n M.omega → Q n := by
    refine M.induct (push a (push k (M.env f)))
      (fun s => M.sub (s 0) (s 1) → ∃ y, M.mem y (s 2) ∧ ∀ i z,
        M.mem i (s 0) → M.atPair (s 3) i z → z = y ∨ M.mem z y) (by sets16410) ?_ ?_
    · exact fun _ => ⟨x,hx,fun i _ hi => (M.laws.empty_spec i hi).elim⟩
    · intro n _ ih
      change Q n at ih
      change Q (M.succ n)
      intro sub
      have nn := sub n ((M.mem_succ _ _).mpr (.inr rfl))
      obtain ⟨y,hy,e⟩ := ih (fun _ t => sub _ ((M.mem_succ _ _).mpr (.inl t)))
      have tn := (hf.2 _ nn).1
      have bound : ∃ b, M.mem b k ∧ (y = b ∨ M.mem y b) ∧
          (M.app f n = b ∨ M.mem (M.app f n) b) := by
        rcases hk.2.2 _ _ hy tn with t|t|t
        · exact ⟨_,tn,.inl t,.inl rfl⟩
        · exact ⟨_,tn,.inr t,.inl rfl⟩
        · exact ⟨_,hy,.inl rfl,.inr t⟩
      obtain ⟨b,hb,u,v⟩ := bound
      refine ⟨b,hb,?_⟩
      intro i z hi p
      rcases (M.mem_succ _ _).mp hi with h|rfl
      · exact trans_le hk hb (e i z h p) u
      · exact (map_at hf p) ▸ v
  obtain ⟨y,hy,e⟩ := hold a ha (fun _ h => h)
  exact ⟨y,hy,fun i hi => e _ _ hi (hf.2 _ hi).2⟩

namespace GenericPair
variable (E : GenericPair.{u}) {a k : E.ground.obj}

theorem lift_cofinal (h : E.ground.CofMap a k) :
    E.extension.CofMap (E.includeGround a) (E.includeGround k) := by
  obtain ⟨f,hf,cof⟩ := h
  obtain ⟨t,app⟩ := E.lift_map hf
  refine ⟨_,t,?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := (E.membership _ _).mp hx
  obtain ⟨i,hi,e⟩ := cof y hy
  refine ⟨_,(E.lift_mem _ _).mpr hi,?_⟩
  rw [app _ hi,E.lift_mem]
  exact e.imp_left (congrArg E.includeGround)

theorem reflect_cofinal (raw : E.relationNames) (ha : E.ground.Ordinal a) (hk : E.ground.Ordinal k)
    (h : E.extension.CofMap (E.includeGround a) (E.includeGround k)) :
    E.ground.CofMap a k := by
  let M := E.ground
  obtain ⟨f,hf,cof⟩ := h
  by_cases non : ∃ x, M.mem x k
  case neg =>
    refine ⟨M.empty,⟨fun t ht => (M.laws.empty_spec _ ht).elim,?_⟩,
      fun x hx => (non ⟨x,hx⟩).elim⟩
    intro x hx
    obtain ⟨y,hy,_⟩ := (E.membership _ _).mp (hf.2 _ ((E.lift_mem _ _).mpr hx)).1
    exact (non ⟨y,hy⟩).elim
  obtain ⟨x,hx⟩ := non
  have nonempty : ∃ i, M.mem i a := by
    obtain ⟨j,hj,_⟩ := cof _ ((E.lift_mem _ _).mpr hx)
    obtain ⟨i,hi,_⟩ := (E.membership _ _).mp hj
    exact ⟨i,hi⟩
  by_cases fin : M.mem a M.omega
  · have ua := (E.lift_mem _ _).mpr fin
    rw [E.lift_omega] at ua
    have ok := (E.ord_iff _).mp hk
    obtain ⟨y,hy,bound⟩ := finite_upper ua ok ((E.lift_mem _ _).mpr hx) hf
    obtain ⟨z,hz,rfl⟩ := (E.membership _ _).mp hy
    obtain ⟨r,hr⟩ := M.relate a k (M.env z) (fun s => s 1 = s 2) (by sets16410)
    obtain ⟨g,hg,gt⟩ := select hr fun _ _ => ⟨z,hz,rfl⟩
    obtain ⟨j,hj⟩ := nonempty
    refine ⟨g,hg,?_⟩
    intro t ht
    obtain ⟨i,hi,p⟩ := cof _ ((E.lift_mem _ _).mpr ht)
    have q := trans_le ok hy p (bound _ hi)
    have gz : M.app g j = z := gt j hj
    exact ⟨j,hj,gz.symm ▸ (q.imp (E.injective _ _) (E.lift_mem _ _).mp)⟩
  obtain ⟨d,c,e,_⟩ := initial ha
  have inf : M.InfiniteCard d := by
    rcases compare_ord c.1 M.omega_ord with t|t|t
    · exact ⟨c,.inl t⟩
    · rcases ord_compare ha M.omega_ord with s|s
      · exact (smaller M.omega_card t (ZFCModel.trans (sub_bound s) (small_of_equinum e))).elim
      · exact (fin s).elim
    · exact ⟨c,.inr t⟩
  obtain ⟨C,sub,le,covers⟩ := E.ground_cover raw inf (small_of_equinum e) hf
  have hit (t) (ht : M.mem t k) : ∃ z, M.mem z C ∧ (t = z ∨ M.mem t z) := by
    obtain ⟨i,hi,q⟩ := cof _ ((E.lift_mem _ _).mpr ht)
    obtain ⟨j,hj,rfl⟩ := (E.membership _ _).mp hi
    obtain ⟨z,hz,eq⟩ := (E.membership _ _).mp (hf.2 _ hi).1
    rw [←eq] at q
    exact ⟨z,covers _ _ hj hz (eq.symm ▸ (hf.2 _ hi).2),
      q.imp (E.injective _ _) (E.lift_mem _ _).mp⟩
  obtain ⟨z,hz,_⟩ := hit x hx
  obtain ⟨g,hg,o⟩ := onto_of_small (ZFCModel.trans le (sym_bound e)) ⟨z,hz⟩
  refine ⟨g,⟨hg.1,fun i hi => ⟨sub _ (hg.2 _ hi).1,(hg.2 _ hi).2⟩⟩,?_⟩
  intro t ht
  obtain ⟨u,hu,p⟩ := hit t ht
  obtain ⟨i,hi,rfl⟩ := o _ hu
  exact ⟨i,hi,p⟩

end GenericPair
end IU16410
