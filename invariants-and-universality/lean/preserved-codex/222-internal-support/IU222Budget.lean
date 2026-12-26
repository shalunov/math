import IU222Heads
open IU16410 IU823FO IU823FO.Machine
noncomputable section
namespace IU222FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}

variable {I A₀ L W U T X A' L' W' U' T' X' : M.obj} {k : N M}

private def which (b : N M) (f g : M.obj) := if b=0 then f else g

private def mark (k b : N M) (w : M.obj) :=
  if b=0 then w else M.sUnion (M.pair w (M.pair k.v k.v))

private theorem mark_spec (k b t : N M) (w : M.obj) :
    M.mem t.v (mark k b w) ↔ M.mem t.v w ∨ b ≠ 0 ∧ t = k := by
  unfold mark
  split
  next e => simp [e]
  next e =>
    rw [M.union_spec]
    constructor
    · rintro ⟨z,hz,h⟩
      rcases (M.pair_spec _ _ _).mp hz with rfl|rfl
      · exact .inl h
      · exact .inr ⟨e,N.ext (((M.pair_spec _ _ _).mp h).elim id id)⟩
    · rintro (h|⟨_,rfl⟩)
      · exact ⟨_,(M.pair_spec _ _ _).mpr (.inl rfl),h⟩
      · exact ⟨_,(M.pair_spec _ _ _).mpr (.inr rfl),(M.pair_spec _ _ _).mpr (.inl rfl)⟩

private theorem budget_split {j l : N M}
    (p : Budget M A₀ L W (S k)) (a : M.mem j.v A₀) (b : M.mem l.v A₀) (ne : j ≠ l) :
    ∃ t, t < val M L j ∧ t < val M L l ∧ t ≠ k ∧
      ¬ (M.mem t.v (read M W j.v) ↔ M.mem t.v (read M W l.v)) := by
  have e : ∃ t, t < val M L j ∧ t < val M L l ∧
      ¬ (M.mem t.v (read M W j.v) ↔ M.mem t.v (read M W l.v)) := by
    rcases total j l with (u|u)|u
    · exact (ne u).elim
    · exact p.2 _ _ a b u
    · obtain ⟨t,d,c,n⟩ := p.2 _ _ b a u
      exact ⟨t,c,d,fun h => n h.symm⟩
  obtain ⟨t,c,d,n⟩ := e
  refine ⟨t,c,d,?_,n⟩
  rintro rfl
  exact n (iff_of_false ((p.1 _ a).2 _ (next _)) ((p.1 _ b).2 _ (next _)))

private theorem merge_seq (M : Model.{u}) (f g : M.obj) :
    ∃ y, ∀ b j : N M, read M y (cp b j).v = read M (which b f g) j.v := by
  obtain ⟨y,e⟩ := seq_exists M (f:=fun v => read M (which (lo v) f g) (hi v).v)
    (by unfold which; fu)
  exact ⟨y,fun _ _ => by rw [e,lo_cp,hi_cp]⟩

private theorem merge_sites (M : Model.{u}) (f g : M.obj) :
    ∃ y, ∀ b j t : N M, read M y (cp (cp b j) t).v = read M (which b f g) (cp j t).v := by
  obtain ⟨y,e⟩ := seq_exists M (f:=fun v => read M (which (lo (lo v)) f g)
    (cp (hi (lo v)) (hi v)).v) (by unfold which; fu)
  exact ⟨y,fun _ _ _ => by simp only [e,lo_cp,hi_cp]⟩

/- Merge two covers by assigning the next bit of their payment strings
    to opposite sides. The physical bit sites and costs do not change. -/
set_option maxHeartbeats 4000000 in
theorem typical_pair {P Q : M.obj → Prop} (h : Typical M I P) (g : Typical M I Q) :
    Typical M I (fun r => P r ∧ Q r) := by
  intro k
  obtain ⟨a,l,w,u,t,x,p,s,e⟩ := h (S k)
  obtain ⟨a',l',w',u',t',x',p',s',e'⟩ := g (S k)
  obtain ⟨a₂,ha⟩ := sep M.omega (p:=fun z => ∃ b j : N M,
    (b=0 ∨ b=1) ∧ M.mem j.v (which b a a') ∧ asN M z = cp b j) (by unfold which; fu)
  have ah (v : N M) : M.mem v.v a₂ ↔ ∃ b j : N M,
      (b=0 ∨ b=1) ∧ M.mem j.v (which b a a') ∧ v = cp b j := by
    rw [ha,asN_v,and_iff_right v.ok]
  obtain ⟨l₂,hl⟩ := merge_seq M l l'
  obtain ⟨x₂,hx⟩ := merge_seq M x x'
  obtain ⟨u₂,hu⟩ := merge_sites M u u'
  obtain ⟨t₂,ht⟩ := merge_sites M t t'
  obtain ⟨w₂,hw⟩ := seq_exists M (f:=fun v => mark k (lo v) (read M (which (lo v) w w') (hi v).v))
    (by unfold mark which; fu)
  have hw' (b j y : N M) : M.mem y.v (read M w₂ (cp b j).v) ↔
      M.mem y.v (read M (which b w w') j.v) ∨ b ≠ 0 ∧ y=k := by
    rw [hw,lo_cp,hi_cp,mark_spec]
  have bp (b : N M) : Budget M (which b a a') (which b l l') (which b w w') (S k) := by
    unfold which; split
    · exact p
    · exact p'
  have bs (b j : N M) (hj : M.mem j.v (which b a a')) :
      Sites M I (which b u u') (which b t t') j (val M (which b l l') j) := by
    by_cases z : b=0
    · simp only [which,z,ite_true] at hj ⊢; exact s _ hj
    · simp only [which,ite_eq_right z] at hj ⊢; exact s' _ hj
  have len (b j : N M) : val M l₂ (cp b j) = val M (which b l l') j := by rw [val,hl]; rfl
  refine ⟨a₂,l₂,w₂,u₂,t₂,x₂,⟨?_,?_⟩,?_,?_⟩
  · intro v hv
    obtain ⟨b,j,_,hj,rfl⟩ := (ah _).mp hv
    rw [len]
    have d := (bp b).1 _ hj
    refine ⟨le_of_lt (Sle.mp d.1),fun n hn z => ?_⟩
    exact ((hw' _ _ _).mp z).elim (d.2 n (trans hn (next _))) (fun q => ne_of_lt hn q.2)
  · intro v y hv hy d
    obtain ⟨b,j,hb,hj,rfl⟩ := (ah _).mp hv
    obtain ⟨c,n,hc,hn,rfl⟩ := (ah _).mp hy
    rw [len,len]
    by_cases eq : b=c
    · subst c
      obtain ⟨i,hj',hn',nk,ne⟩ := budget_split (bp b) hj hn (fun z => ne_of_lt d (z ▸ rfl))
      refine ⟨i,hj',hn',?_⟩
      simpa only [hw',nk,and_false,or_false] using ne
    · have j0 := ((bp b).1 _ hj).2 k (next _)
      have n0 := ((bp c).1 _ hn).2 k (next _)
      refine ⟨k,Sle.mp ((bp b).1 _ hj).1,Sle.mp ((bp c).1 _ hn).1,?_⟩
      simp only [hw',j0,n0,false_or,and_true]
      rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;> simp [nz] at eq ⊢
  · intro v hv
    obtain ⟨b,j,_,hj,rfl⟩ := (ah _).mp hv
    simpa only [Sites,hl,hu,val,ht] using bs b j hj
  · intro r hr ne
    have put (b j : N M) (hb : b=0 ∨ b=1) (hj : M.mem j.v (which b a a'))
        (d : Hit M (which b u u') (which b t t') (which b x x') r j (val M (which b l l') j)) :
        M.mem (cp b j).v a₂ ∧ Hit M u₂ t₂ x₂ r (cp b j) (val M l₂ (cp b j)) := by
      refine ⟨(ah _).mpr ⟨_,_,hb,hj,rfl⟩,?_⟩
      simpa only [Hit,hl,hu,val,ht,row,hx] using d
    by_cases z : P r
    · obtain ⟨j,hj,b⟩ := e' r hr (fun q => ne ⟨z,q⟩)
      exact ⟨_,put 1 j (.inr rfl) (by simpa [which,nz] using hj) (by simpa [which,nz] using b)⟩
    · obtain ⟨j,hj,b⟩ := e r hr z
      exact ⟨_,put 0 j (.inl rfl) (by simpa [which] using hj) (by simpa [which] using b)⟩

end IU222FO
