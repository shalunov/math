import IntegralPivot1636

/-! Triangular induction gives both generation and linear independence
for the local images, without a ground specialization of the guest. -/
noncomputable section
namespace IU.Model1636.Integral
open IU1645
open scoped Classical
variable {A J : Type} [CompleteBooleanAlgebra A] {p q : A}
    {G : GroupName A lam} {h : G.abelian ⊤} {s : Permits A V} {n : ℕ}

theorem support_add_one [DecidableEq J] {i : J} {u : Word J} {k : ℤ} (hi : i ∉ u.support) (hk : k ≠ 0) :
    (Finsupp.single i k + u).support = insert i u.support := by
  ext j
  by_cases e : i = j
  · subst j
    simp [Finsupp.notMem_support_iff.mp hi,hk]
  · simp [Ne.symm e]

namespace Sec
def permitted (h : G.abelian ⊤) (s : Permits A V) (n : ℕ) : Permits A Pivot :=
  {t | ∃ u, Best h s n t.2 t.1.1 t.1.2 u}

def liftGen (h : G.abelian ⊤) (k : Pivot) : Sec h := gen h k.2

theorem lift_repr {x : Sec h} {u : Word V} (hp : ⊥ < p) (hu : active s p u)
    (he : restrict p (n • x) = restrict p (eval (gen h) u)) :
    ∃ q, ⊥ < q ∧ q ≤ p ∧ ∃ w, active (permitted h s n) q w ∧
      restrict q (n • x) = restrict q (n • eval (liftGen h) w) := by
  have aux (i : V) : ∀ (r : A), ⊥ < r → ∀ (y : Sec h) (v : Word V), active s r v →
      i ∈ v.support → leads i v → restrict r (n • y) = restrict r (eval (gen h) v) →
      ∃ q, ⊥ < q ∧ q ≤ r ∧ ∃ w, active (permitted h s n) q w ∧
        restrict q (n • y) = restrict q (n • eval (liftGen h) w) := by
    induction i using (wellFounded_lt (α := V)).induction with
    | h i ih =>
      intro r hr y v hv hi hl hf
      obtain ⟨b,hb,hbr,j,z,hz⟩ := pivot_exists hr hv hi hl hf
      obtain ⟨k,t,ht,hlt,he'⟩ := reduce hz hb (hv.down hbr) hl ((action h).eq_down hbr hf)
      have rec' : ∃ q, ⊥ < q ∧ q ≤ b ∧ ∃ w, active (permitted h s n) q w ∧
          restrict q (n • (y - k • gen h j)) = restrict q (n • eval (liftGen h) w) := by
        by_cases et : t = 0
        · exact ⟨b,hb,le_rfl,0,fun _ hl => by simp at hl,by simpa [et] using he'⟩
        obtain ⟨a,ha,hmax⟩ := t.support.exists_max_image id (Finsupp.support_nonempty_iff.mpr et)
        exact ih a (hlt _ ha) b hb _ t ht ha hmax he'
      obtain ⟨q,hq,hqb,w,hw,hw'⟩ := rec'
      have hs : ((i,j),b) ∈ permitted h s n := ⟨z,hz⟩
      refine ⟨q,hq,hqb.trans hbr,_,hw.add ((active.single hs k).down hqb),?_⟩
      rw [map_add,eval_one,smul_add,map_add,← hw',smul_sub,map_sub]
      exact (sub_add_cancel _ _).symm
  by_cases eu : u = 0
  · exact ⟨p,hp,le_rfl,0,fun _ hl => by simp at hl,by simpa [eu] using he⟩
  obtain ⟨i,hi,hmax⟩ := u.support.exists_max_image id (Finsupp.support_nonempty_iff.mpr eu)
  exact aux i p hp x u hu hi hmax he

theorem getBest {w : Word Pivot} {k : Pivot} (hw : active (permitted h s n) p w)
    (hk : k ∈ w.support) : ∃ u, Best h s n p k.1 k.2 u := by
  obtain ⟨r,⟨u,hu⟩,hpr⟩ := hw k hk
  exact ⟨u,hu.down hpr⟩

theorem lower_repr {w : Word Pivot} {i : V} (hw : active (permitted h s n) p w)
    (hl : ∀ k ∈ w.support, k.1 < i) :
    ∃ v, active s p v ∧ v i = 0 ∧
      restrict p (n • eval (liftGen h) w) = restrict p (eval (gen h) v) := by
  induction w using Finsupp.induction with
  | zero => exact ⟨0,fun _ h' => by simp at h',rfl,by simp⟩
  | single_add k a w hk ha ih =>
    obtain ⟨u,hu⟩ := getBest hw (k := k) (by rw [support_add_one hk ha]; simp)
    unfold active at hw
    rw [support_add_one hk ha] at hw hl
    have hi := hl k (Finset.mem_insert_self ..)
    have h0 : u i = 0 := Finsupp.notMem_support_iff.mp (fun h' => hi.not_ge (hu.lead i h'))
    obtain ⟨v,hv,hvi,he⟩ := ih (fun j hj => hw j (Finset.mem_insert_of_mem hj))
      (fun j hj => hl j (Finset.mem_insert_of_mem hj))
    refine ⟨_,(hu.live.scale a).add hv,by simp [h0,hvi],?_⟩
    rw [map_add,eval_one,smul_add,map_add,he,smul_comm n a,map_zsmul,liftGen,hu.eq,
      map_add,map_zsmul,map_add,map_zsmul]

theorem lift_free (hf : Free (action h) (gen h) s) (hp : ⊥ < p)
    {w : Word Pivot} (hw : active (permitted h s n) p w)
    (he : restrict p (n • eval (liftGen h) w) = 0) : w = 0 := by
  by_contra hn
  obtain ⟨k,hk,hmax⟩ := w.support.exists_max_image Prod.fst (Finsupp.support_nonempty_iff.mpr hn)
  obtain ⟨u,hu⟩ := getBest hw hk
  have hl : ∀ j ∈ (w.erase k).support, j.1 < k.1 := by
    intro j hj
    rw [Finsupp.support_erase,Finset.mem_erase] at hj
    refine lt_of_le_of_ne (hmax j hj.2) fun e => hj.1 (Prod.ext e ?_)
    obtain ⟨t,ht⟩ := getBest hw hj.2
    rw [e] at ht
    exact ht.unique hu hp
  have ha : active (permitted h s n) p (w.erase k) := by
    intro j hj
    rw [Finsupp.support_erase,Finset.mem_erase] at hj
    exact hw j hj.2
  obtain ⟨v,hv,hvi,hev⟩ := lower_repr ha hl
  have hall : restrict p (eval (gen h) (v + w k • u)) = 0 := by
    rw [map_add,map_zsmul,map_add,map_zsmul,← hev,← hu.eq,← map_zsmul,smul_comm (w k) n,
      ← map_add,← smul_add]
    change restrict p (n • (eval (liftGen h) (w.erase k) + w k • liftGen h k)) = 0
    rw [← eval_one,← map_add,Finsupp.erase_add_single]
    exact he
  have hz := hf p hp _ (hv.add (hu.live.scale (w k))) hall
  have hz' := DFunLike.congr_fun hz k.1
  change v k.1 + w k * u k.1 = 0 at hz'
  rw [hvi,zero_add] at hz'
  exact mul_ne_zero (Finsupp.mem_support_iff.mp hk) hu.pos.ne' hz'
end Sec
end IU.Model1636.Integral
