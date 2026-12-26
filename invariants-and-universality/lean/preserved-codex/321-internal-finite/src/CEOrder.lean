import CEReadouts
open IU16410 IU823FO Classical
noncomputable section
namespace CE321
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k l : Γ → M.obj} {a b c x y z : M.obj}
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

variable {r s t d : M.obj}
structure Linear (M : Model.{u}) (a r : M.obj) : Prop where
  irrefl : ∀ x, M.mem x a → ¬ M.atPair r x x
  trans : ∀ x y z, M.mem x a → M.mem y a → M.mem z a →
    M.atPair r x y → M.atPair r y z → M.atPair r x z
  cmp : ∀ x y, M.mem x a → M.mem y a → M.atPair r x y ∨ x = y ∨ M.atPair r y x
structure Well (M : Model.{u}) (a r : M.obj) : Prop extends Linear M a r where
  least : ∀ d, M.sub d a → ∀ x, M.mem x d →
    ∃ y, M.mem y d ∧ ∀ z, M.mem z d → ¬ M.atPair r z y

theorem Linear.finite (h : Linear M a r) (s : Small M a) : Well M a r := by
  refine ⟨h,?_⟩
  intro d k x hx
  have w : ∃ y, M.mem y d ∧ ∀ z, M.mem z d → ¬ M.atPair r z y := by
    apply inductionSet (p:=fun b => ∃ y, M.mem y d ∧ ∀ z, M.mem z b → ¬ M.atPair r z y)
      _ (s.down k) _ _
    · ob
    · exact ⟨x,hx,fun _ hz => (M.empty_spec _ hz).elim⟩
    intro b t l ht ih
    obtain ⟨y,hy,p⟩ := ih
    by_cases g : M.atPair r t y
    · refine ⟨t,ht,fun z hz e => ?_⟩
      rcases (mem_add _ _ _).mp hz with u|rfl
      · exact p z u (h.trans z t y (k _ (l _ u)) (k _ ht) (k _ hy) e g)
      · exact h.irrefl _ (k _ ht) e
    · refine ⟨y,hy,fun z hz e => ?_⟩
      rcases (mem_add _ _ _).mp hz with u|rfl
      · exact p _ u e
      · exact g e
  exact w

def elemOrder (M : Model.{u}) (a : M.obj) := rel M a a M.mem
theorem at_elem (a x y : M.obj) :
    M.atPair (elemOrder M a) x y ↔ M.mem x a ∧ M.mem y a ∧ M.mem x y :=
  at_rel _ _ _ _ (by ob)
theorem natWell (n : N M) : Well M n.v (elemOrder M n.v) := by
  have sub : M.sub n.v M.omega := by
    apply D.ind (r:=fun m => M.sub m.v M.omega) _ (emsub _) _ n
    · ob
    intro m ih z hz
    rcases (mem_add _ _ _).mp hz with h|rfl
    · exact ih _ h
    · exact m.ok
  apply Linear.finite _ (nsmall n)
  constructor
  · intro x hx e; exact ir (M:=M) ⟨x,sub _ hx⟩ ((at_elem _ _ _).mp e).2.2
  · intro x y z hx hy hz u v
    exact (at_elem _ _ _).mpr ⟨hx,hz,IU823FO.trans
      (a:=(⟨x,sub _ hx⟩ : N M)) (b:=⟨y,sub _ hy⟩) (c:=⟨z,sub _ hz⟩)
      ((at_elem _ _ _).mp u).2.2 ((at_elem _ _ _).mp v).2.2⟩
  · intro x y hx hy
    rcases total (M:=M) ⟨x,sub _ hx⟩ ⟨y,sub _ hy⟩ with (e|e)|e
    · exact .inr (.inl (congrArg N.v e))
    · exact .inl ((at_elem _ _ _).mpr ⟨hx,hy,e⟩)
    · exact .inr (.inr ((at_elem _ _ _).mpr ⟨hy,hx,e⟩))

def diffAt (M : Model.{u}) (a r x y i : M.obj) :=
  M.mem i a ∧ ¬ M.mem i x ∧ M.mem i y ∧
    ∀ j, M.mem j a → M.atPair r j i → (M.mem j x ↔ M.mem j y)
def powerOrder (M : Model.{u}) (a r : M.obj) :=
  rel M (M.power a) (M.power a) fun x y => ∃ i, diffAt M a r x y i
theorem powAt (a r x y : M.obj) :
    M.atPair (powerOrder M a r) x y ↔
      M.mem x (M.power a) ∧ M.mem y (M.power a) ∧ ∃ i, diffAt M a r x y i :=
  at_rel _ _ _ _ (by unfold diffAt; ob)

theorem Well.power (h : Well M a r) (s : Small M a) : Well M (M.power a) (powerOrder M a r) := by
  apply Linear.finite _ s.power
  constructor
  · intro x _ t; obtain ⟨_,_,_,_,no,yes,_⟩ := (powAt _ _ _ _).mp t; exact no yes
  · intro x y z hx _ hz e f
    obtain ⟨_,_,i,hi,ix,iy,l⟩ := (powAt _ _ _ _).mp e
    obtain ⟨_,_,j,hj,jy,jz,k⟩ := (powAt _ _ _ _).mp f
    apply (powAt _ _ _ _).mpr
    refine ⟨hx,hz,?_⟩
    rcases h.cmp i j hi hj with u|rfl|u
    · exact ⟨i,hi,ix,(k i hi u).mp iy,fun t ht ht' =>
        (l t ht ht').trans (k t ht (h.trans _ _ _ ht hi hj ht' u))⟩
    · exact (jy iy).elim
    · exact ⟨j,hj,fun e => jy ((l _ hj u).mp e),jz,fun t ht ht' =>
        (l t ht (h.trans _ _ _ ht hj hi ht' u)).trans (k t ht ht')⟩
  · intro x y hx hy
    obtain ⟨d,e⟩ := sep a (p:=fun t => ¬ (M.mem t x ↔ M.mem t y)) (by ob)
    by_cases p : ∃ z, M.mem z d
    · obtain ⟨z,hz⟩ := p
      obtain ⟨i,hi,f⟩ := h.least d (fun _ u => ((e _).mp u).1) _ hz
      obtain ⟨a',b⟩ := (e i).mp hi
      have k (j) (hj : M.mem j a) (g : M.atPair r j i) : M.mem j x ↔ M.mem j y :=
        byContradiction fun t => f j ((e _).mpr ⟨hj,t⟩) g
      by_cases w : M.mem i x
      · exact .inr (.inr ((powAt _ _ _ _).mpr ⟨hy,hx,i,a',fun l => b (iff_of_true w l),w,
          fun j hj g => (k j hj g).symm⟩))
      · exact .inl ((powAt _ _ _ _).mpr ⟨hx,hy,i,a',w,
          byContradiction fun l => b (iff_of_false w l),k⟩)
    · right; left; apply M.ext; intro z
      by_cases hz : M.mem z a
      · exact byContradiction fun w => p ⟨z,(e z).mpr ⟨hz,w⟩⟩
      · exact iff_of_false (fun k => hz ((M.power_spec _ _).mp hx _ k))
          (fun k => hz ((M.power_spec _ _).mp hy _ k))

def lex (M : Model.{u}) (D r s : M.obj) :=
  rel M D D fun x y => M.atPair r (fst M x) (fst M y) ∨
    (fst M x = fst M y ∧ M.atPair (read M s (fst M x)) (snd M x) (snd M y))
def family (M : Model.{u}) (a b : M.obj) :=
  M.sUnion (img M a fun i => img M (read M b i) (M.ordered i))
theorem in_family (a b z : M.obj) : M.mem z (family M a b) ↔
    ∃ i j, M.mem i a ∧ M.mem j (read M b i) ∧ z = M.ordered i j := by
  let f := fun i => img M (read M b i) (M.ordered i)
  have d : V (base M) f := by unfold f; ob
  have t (i : M.obj) : V (base M) (M.ordered i) := by ob
  rw [family,M.union_spec]
  constructor
  · rintro ⟨v,h,u⟩; obtain ⟨i,hi,rfl⟩ := (mem_img _ d _).mp h
    obtain ⟨j,hj,rfl⟩ := (mem_img _ (t i) _).mp u
    exact ⟨i,j,hi,hj,rfl⟩
  · rintro ⟨i,j,hi,hj,rfl⟩
    exact ⟨_,(mem_img _ d _).mpr ⟨i,hi,rfl⟩,(mem_img _ (t i) _).mpr ⟨j,hj,rfl⟩⟩
theorem split_key (e : M.mem z (family M a b)) :
    M.mem (fst M z) a ∧ M.mem (snd M z) (read M b (fst M z)) ∧
      z = M.ordered (fst M z) (snd M z) := by
  obtain ⟨i,j,hi,hj,rfl⟩ := (in_family _ _ _).mp e
  simp only [fst_ord,snd_ord]; exact ⟨hi,hj,True.intro⟩
theorem lexAt (r s : M.obj) (l : M.mem x d) (k : M.mem y d) :
    M.atPair (lex M d r s) x y ↔ M.atPair r (fst M x) (fst M y) ∨
    (fst M x = fst M y ∧ M.atPair (read M s (fst M x)) (snd M x) (snd M y)) := by
  rw [lex,at_rel _ _ _ _ (by pf),and_iff_right l,and_iff_right k]

theorem lexWell (p : Well M a r) (q : ∀ i, M.mem i a → Well M (read M b i) (read M s i)) :
    Well M (family M a b) (lex M (family M a b) r s) := by
  constructor
  · constructor
    · intro x hx h
      obtain ⟨l,k,_⟩ := split_key hx
      exact ((lexAt _ _ hx hx).mp h).elim (p.irrefl _ l) fun e => (q _ l).irrefl _ k e.2
    · intro x y z hx hy hz e f
      obtain ⟨u,h,_⟩ := split_key hx
      obtain ⟨v,k,_⟩ := split_key hy
      obtain ⟨w,m,_⟩ := split_key hz
      apply (lexAt _ _ hx hz).mpr
      rcases (lexAt _ _ hx hy).mp e with i|⟨i,j⟩ <;>
        rcases (lexAt _ _ hy hz).mp f with l|⟨l,g⟩
      · exact .inl (p.trans _ _ _ u v w i l)
      · exact .inl (l ▸ i)
      · exact .inl (i.symm ▸ l)
      · rw [← i] at k g; rw [← l,← i] at m
        exact .inr ⟨i.trans l,(q _ u).trans _ _ _ h k m j g⟩
    · intro x y hx hy
      obtain ⟨u,h,e⟩ := split_key hx
      obtain ⟨v,k,f⟩ := split_key hy
      rw [lexAt _ _ hx hy,lexAt _ _ hy hx]
      rcases p.cmp _ _ u v with i|i|i
      · exact .inl (.inl i)
      · rw [← i] at k
        rcases (q _ u).cmp _ _ h k with l|l|l
        · exact .inl (.inr ⟨i,l⟩)
        · rw [← i,← l] at f; exact .inr (.inl (e.trans f.symm))
        · exact .inr (.inr (.inr ⟨i.symm,by rwa [← i]⟩))
      · exact .inr (.inr (.inl i))
  · intro d sub x hx
    have root := fstDef M (V.root M)
    have proj (z) (h : M.mem z d) := (mem_img d root _).mpr ⟨z,h,rfl⟩
    have bound : M.sub (img M d (fst M)) a := by
      intro i hi; obtain ⟨z,h,rfl⟩ := (mem_img _ root _).mp hi
      exact (split_key (sub _ h)).1
    obtain ⟨i,hi,m⟩ := p.least _ bound _ (proj x hx)
    have ai := bound _ hi
    obtain ⟨u,hu,rfl⟩ := (mem_img _ root _).mp hi
    obtain ⟨C,c⟩ := sep (read M b (fst M u))
      (p:=fun j => M.mem (M.ordered (fst M u) j) d) (by pf)
    have inC (z) (h : M.mem z d) (e : fst M z = fst M u) : M.mem (snd M z) C := by
      obtain ⟨_,k,l⟩ := split_key (sub _ h)
      rw [c,← e]; exact ⟨k,by rwa [← l]⟩
    obtain ⟨j,hj,n⟩ := (q _ ai).least C (fun _ h => ((c _).mp h).1) _ (inC _ hu rfl)
    have hv := ((c _).mp hj).2
    refine ⟨_,hv,fun z hz h => ?_⟩
    rw [lexAt _ _ (sub _ hz) (sub _ hv),fst_ord,snd_ord] at h
    rcases h with k|⟨k,l⟩
    · exact m _ (proj _ hz) k
    · rw [k] at l; exact n _ (inC _ hz k) l
end CE321
