import YuCuts

/-! Charge another first exit at each leaf of the stopping tree. The
injection drops the known initial segment of an actual canonical word.
The proof uses finite counters instead of division of measure values. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8114
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {f g : Γ → M.obj}

namespace Exit
variable {U r s a : Real M} {m n t b k : N M}

def PartAt (U : Real M) (k n : N M) (a : Real M) (m : N M) (r : Real M) :=
  Agree a r m ∧ Hits U k n r
def amount (U : Real M) (k n : N M) (a : Real M) (m : N M) :=
  size (PartAt U k n a m) n
def Gain (b u v : N M) := plus (stretch v b) u ≤ stretch u b

theorem partR (U : Real M) (k n : N M) (a : Real M) (m : N M) :
    Region M (PartAt U k n a m) :=
  fun r => (agreeD (RV.const a) r (Num.const m)).and (hitsR U k n r)

theorem partL (U : Real M) (k : N M) (a : Real M) (l : m ≤ n) :
    Local n (PartAt U k n a m) :=
  fun r s z h => ⟨fun i g => (h.1 i g).trans (z i (tll g l)),hitsL U k n r s z h.2⟩

theorem amountD (U : Real M) (k : N M) (p : Num A i) (r : RV A x) (q : Num A j) :
    Num A (fun z => amount U k (i z) (x z) (j z)) := by
  apply countD (P:=fun z => slice (PartAt U k (i z) (x z) (j z)) (i z))
  apply D.exR
  let w := (Num.norm (V.last A)).up
  let a := RV.view (V.last A.up)
  exact (w.eq (cylD a p.up.up)).and ((agreeD r.up.up a q.up.up).and
    (hitsD U (Num.const k) p.up.up a))

theorem gainD (b : N M) (a : Num A i) (c : Num A j) :
    D A (fun z => Gain b (i z) (j z)) :=
  ((stretchD c (Num.const b)).add a).le (stretchD a (Num.const b))

theorem gain_add {p q r s : N M} (u : Gain b p q) (v : Gain b r s) :
    Gain b (plus p r) (plus q s) := by
  rw [Gain,stretch_add,stretch_add,add_swap]
  exact sum_mono u v

theorem piece_power (e : Ends U k m a) (t : N M) :
    amount U k (plus m t) a m = pow t := by
  have same : PartAt U k (plus m t) a m = fun r => Agree a r m := by
    funext r; apply propext
    exact ⟨And.left,fun h => ⟨h,m,leP _ _,localization U k m a r h e⟩⟩
  have d : Region M (fun r => Agree a r m) := fun r => agreeD (RV.const a) r (Num.const m)
  have l : Local m (fun r => Agree a r m) :=
    fun _ _ u v i j => (v i j).trans (u i j)
  have one : size (fun r => Agree a r m) m = 1 := by
    apply Card.value
    apply Card.one (a:=Cyl a m)
    intro w
    exact ⟨fun ⟨_,v,h⟩ => v.trans (cyl_eq h).symm,fun z => ⟨a,z,fun _ _ => rfl⟩⟩
  rw [amount,same,size_scale d l,one]
  rfl

theorem reassemble (h : Agree a r m) (v : Agree a s m)
    (e : Agree (tail r m) (tail s m) t) : Agree r s (plus m t) := by
  intro i l
  rcases split_sum _ _ _ l with p|⟨j,p,rfl⟩
  · exact (h _ p).symm.trans (v _ p)
  simpa only [tail_bit] using e j p

def suffix (m t w : N M) := Cyl (tail (sample w) m) t
theorem suffix_word (m t : N M) (r : Real M) :
    suffix m t (Cyl r (plus m t)) = Cyl (tail r m) t :=
  (cyl_eq (tail_agree (agreeCyl (sample_mem _)))).symm

theorem piece_le (e : Ends U k m a) (t : N M) :
    amount U (S k) (plus m t) a m ≤ charge U 0 t := by
  have d : Inside (suffix m t) := graph_exists
    (cylD (tailD (sampleD (Num.norm (V.root M))) (Num.const m)) (Num.const t))
  apply (size_card (partR U (S k) (plus m t) a m) _).le (hit_count U 0 t) d
  · rintro _ ⟨r,rfl,g,j,l,h⟩
    obtain ⟨v,q,p,u,rfl⟩ := previous h
    have z := unique p (localization _ _ _ _ _ g e)
    subst v
    exact ⟨_,suffix_word _ _ _,Cyl (tail r m) q,by rw [Cyl,lo_tab]; exact drop_add l,
      u.1,own _ _⟩
  rintro _ _ ⟨r,rfl,g,_⟩ ⟨s,rfl,v,_⟩ eq
  rw [suffix_word,suffix_word] at eq
  exact cyl_eq (reassemble g v (agreeCyl (by rw [eq]; exact own _ _)))

theorem piece_gain (e : Ends U k m a)
    (h : ∀ t, plus (stretch (charge U 0 t) b) (pow t) ≤ stretch (pow t) b)
    (t : N M) : Gain b (amount U k (plus m t) a m) (amount U (S k) (plus m t) a m) := by
  rw [piece_power e,Gain]
  exact ll (monoL _ (stretch_mono _ (piece_le e t))) (h t)

theorem bit_split (a : Real M) (m : N M) (i : N M) (h : i = 0 ∨ i = 1) :
    ∃ r, Agree a r m ∧ bit r m = i := by
  obtain ⟨r,e⟩ := child (n:=m) (w:=Cyl a m) ⟨_,rfl⟩ h
  rw [cyl_extend] at e
  obtain ⟨c,d⟩ := extend_inj (n:=m) ⟨a,rfl⟩ ⟨r,rfl⟩ e
  exact ⟨r,agreeCyl (by rw [c]; exact own _ _),d.symm⟩

theorem parts_split (l : S m ≤ n) (u : Agree a r m) (v : Agree a s m)
    (z : bit r m = 0) (o : bit s m = 1) (U : Real M) (k : N M) :
    amount U k n a m = plus (amount U k n r (S m)) (amount U k n s (S m)) := by
  apply size_add (partR _ _ _ _ _) (partR _ _ _ _ _) (partL _ _ _ l)
  · exact fun _ h g => nz (o.symm.trans ((g.1 _ (next _)).trans
      ((h.1 _ (next _)).symm.trans z)))
  intro t
  constructor
  · rintro ⟨ag,p⟩
    have d : bit t m = 0 ∨ bit t m = 1 := by unfold bit; split <;> simp
    rcases d with d|d
    · exact .inl ⟨fun i hi => (ltS.mp hi).elim (by rintro rfl; exact z.trans d.symm)
        (fun g => (u i g).symm.trans (ag i g)),p⟩
    exact .inr ⟨fun i hi => (ltS.mp hi).elim (by rintro rfl; exact o.trans d.symm)
      (fun g => (v i g).symm.trans (ag i g)),p⟩
  rintro (⟨h,d⟩|⟨h,d⟩)
  · exact ⟨fun i g => (u i g).trans (h i (trans g (next _))),d⟩
  exact ⟨fun i g => (v i g).trans (h i (trans g (next _))),d⟩

end Exit
end IU8114
