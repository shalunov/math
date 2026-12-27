import InternalWords1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option maxRecDepth 7600

namespace IU1796.Ground
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 Classical
variable {M : ZFCModel.{0}} (G : GroupCode M) {t k : M.obj}

variable {H : GroupCode M} {W f : M.obj}

theorem words_reflect (j : Embedding G H f)
    (inv : ∀ x, M.mem x G.carrier → M.app f (G.inverse x) = H.inverse (M.app f x))
    (h : Satisfies H W) : Satisfies G W := by
  intro n v s w hn hv hs a l x ha hl letters word
  obtain ⟨p,scan,px⟩ := word
  obtain ⟨b,hb,B⟩ := post ha j.1.1
  obtain ⟨r,hr,R⟩ := post hl j.1.1
  obtain ⟨u,hu,U⟩ := post scan.map j.1.1
  have L := (letter_iff G hv ha hl).mp letters
  have lit : Letters M H.inv n v s b r := by
    apply (letter_iff H hv hb hr).mpr
    intro i hi
    rw [R i hi,B _ (hv.2 _ hi).1]
    constructor
    · intro neg
      rw [(L i hi).1 neg,inv _ (ha.2 _ (hv.2 _ hi).1).1]
    · intro pos
      rw [(L i hi).2 pos]
  have zero : M.mem M.empty (M.succ n) := by
    rcases M.omega_ord.2.2 _ _ M.laws.infinity.1.1 hn with e|lt|gt
    · exact (M.mem_succ _ _).mpr (.inr e)
    · exact (M.mem_succ _ _).mpr (.inl lt)
    · exact (M.laws.empty_spec _ gt).elim
  have mapscan : WordScan H r n u := by
    refine ⟨hu,?_,?_⟩
    · rw [U _ zero,scan.start,j.1.2.1]
    · intro i hi
      have ik : M.mem i (M.succ n) := (M.mem_succ _ _).mpr (.inl hi)
      have sk : M.mem (M.succ i) (M.succ n) := by
        have si := M.laws.infinity.1.2 _ (M.omega_ord.1 _ hn _ hi)
        rcases M.omega_ord.2.2 _ _ si hn with e|lt|gt
        · exact (M.mem_succ _ _).mpr (.inr e)
        · exact (M.mem_succ _ _).mpr (.inl lt)
        · rcases (M.mem_succ _ _).mp gt with m|e
          · exact (not_self M _ (M.omega_ord.2.1 _ hn _ hi _ m)).elim
          · exact (not_self M _ (e ▸ hi)).elim
      rw [U _ sk,U _ ik,R _ hi,scan.step _ hi]
      exact j.1.2.2 _ _ (scan.map.2 _ ik).1 (hl.2 _ hi).1
  have m := (pair_domain scan.map px).1
  have atEnd : M.app u n = M.app f x := (U _ m).trans (congrArg (M.app f) (map_at scan.map px))
  have eq := h _ _ _ w hn hv hs b r (M.app f x) hb hr lit
    ⟨u,mapscan,atEnd ▸ (hu.2 _ m).2⟩
  exact j.2 _ _ (pair_domain scan.map px).2 G.unit_mem (eq.trans j.1.2.1.symm)

theorem reverse_copy (j : Copy G H f) : ∃ r, Copy H G r := by
  obtain ⟨r,m,i,o,e⟩ := ZFCModel.inverse j.map j.inj j.onto
  refine ⟨r,m,i,o,?_,?_,?_⟩
  · rw [← j.unit,e _ G.unit_mem]
  · intro a b ha hb
    obtain ⟨x,hx,rfl⟩ := j.onto _ ha
    obtain ⟨y,hy,rfl⟩ := j.onto _ hb
    rw [← j.prod _ _ hx hy,e _ hx,e _ hy,e _ (product_mem G hx hy)]
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := j.onto _ ha
    rw [← j.inv _ hx,e _ hx,e _ (inverse_mem G hx)]

theorem copy_words (j : Copy G H f) : Satisfies G W ↔ Satisfies H W := by
  obtain ⟨_,r⟩ := reverse_copy G j
  exact ⟨words_reflect H ⟨⟨r.map,r.unit,r.prod⟩,r.inj⟩ r.inv,
    words_reflect G ⟨⟨j.map,j.unit,j.prod⟩,j.inj⟩ j.inv⟩

theorem dense_words {s ι d : M.obj} (g : DenseGuest G t k H s ι d)
    (h : Satisfies G W) : Satisfies H W := by
  apply words_reflect H g.embedding.1 _ h
  intro x hx
  rw [g.point _ (inverse_mem H hx),g.point _ hx,g.restriction.inv _ hx]

def Abelian := ∀ x y, M.mem x G.carrier → M.mem y G.carrier → G.prod x y = G.prod y x

theorem copy_abelian (j : Copy G H f) : Abelian G ↔ Abelian H := by
  constructor
  · intro h a b ha hb
    obtain ⟨x,hx,rfl⟩ := j.onto _ ha
    obtain ⟨y,hy,rfl⟩ := j.onto _ hb
    rw [← j.prod _ _ hx hy,← j.prod _ _ hy hx,h _ _ hx hy]
  · intro h x y hx hy
    apply j.inj _ _ (product_mem G hx hy) (product_mem G hy hx)
    rw [j.prod _ _ hx hy,j.prod _ _ hy hx,h _ _ (j.map.2 _ hx).1 (j.map.2 _ hy).1]

end IU1796.Ground
