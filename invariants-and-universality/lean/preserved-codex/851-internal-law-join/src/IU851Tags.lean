import IU851Events
open IU823FO IU16410 Classical
noncomputable section
namespace IU851.Join
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1900000
set_option maxRecDepth 3500

def full (M : Model.{u}) := Cut M (M.power (M.power M.omega))
  (fun p => ∃ i j : N M, i < j ∧ p = M.ordered i.v j.v)

theorem one845 (M : Model.{u}) : IU845.One M.omega (full M) := by
  intro p
  change M.mem p (full M) ↔ _
  unfold full
  rw [cut_spec _ (by fo)]
  constructor
  · rintro ⟨_,i,j,k,e⟩
    exact ⟨_,_,i.ok,j.ok,k,(op845 _ _ _).mpr e⟩
  · rintro ⟨x,y,hx,hy,k,e⟩
    obtain rfl := (op845 _ _ _).mp e
    exact ⟨tuple_bound hx hy,⟨x,hx⟩,⟨y,hy⟩,k,rfl⟩

theorem full_unique {o : M.obj} (h : IU845.One M.omega o) : o = full M :=
  M.ext _ _ fun p => (h p).trans (one845 M p).symm

theorem full_ne_zero (M : Model.{u}) : full M ≠ M.empty := by
  have h := (one845 M (M.ordered M.empty M.one)).mpr
    ⟨_,_,(0 : N M).ok,(1 : N M).ok,IU823FO.next 0,(op845 _ _ _).mpr rfl⟩
  exact fun e => M.empty_spec _ (e ▸ h)

theorem tag_not_frac (M : Model.{u}) : ¬ IU845.Frac M.omega M.empty := by
  rintro ⟨x,y,_,_,_,e⟩
  have a := (op845 _ _ _).mp e
  exact M.empty_spec (M.pair x x) (a.symm ▸
    (M.pair_spec (M.pair x x) (M.pair x y) _).mpr (.inl rfl))

theorem full_ne_tag (M : Model.{u}) : full M ≠ M.one := by
  intro e
  have h : M.mem M.empty M.one := IU823FO.next (0 : N M)
  exact tag_not_frac M ((one845 M _).mp (e.symm ▸ h))

/-- Swap the exceptional singleton tag and the full rational lower cut.
No other element is moved. -/
def swap (M : Model.{u}) (v : M.obj) :=
  if v = M.one then full M else if v = full M then M.one else v

theorem swap_one (M : Model.{u}) : swap M M.one = full M := by simp [swap]
theorem swap_zero (M : Model.{u}) : swap M M.empty = M.empty := by
  simp [swap,(one_ne_zero M).symm,(full_ne_zero M).symm]

theorem involution (x : M.obj) : swap M (swap M x) = x := by
  by_cases a : x = M.one
  · subst x; simp [swap,full_ne_tag]
  by_cases b : x = full M
  · subst x; simp [swap,full_ne_tag]
  simp [swap,a,b]

theorem swap_inj {x y : M.obj} : swap M x = swap M y ↔ x = y :=
  ⟨fun e => by rw [←involution x,←involution y,e],congrArg _⟩

theorem valid_not_full {x : M.obj} (u : UnitValue M x) : x ≠ full M := by
  rintro rfl
  obtain ⟨i,j,h,n⟩ := ((u.resolve_left (full_ne_zero M)).resolve_left (full_ne_tag M)).2.2.2
  exact n (.inr ⟨full_ne_tag M,(one845 M _).mpr
    ⟨_,_,i.ok,j.ok,h,(op845 _ _ _).mpr rfl⟩⟩)

theorem below_swap {x : M.obj} (u : UnitValue M x) (i j : N M) :
    M.atPair (swap M x) i.v j.v ↔ Below M x i j := by
  by_cases e : x = M.one
  · subst x
    simp only [swap_one,Below,ne_eq,not_true_eq_false,false_and,or_false,true_and]
    rw [Sets.atPair,show M.mem (M.ordered i.v j.v) (full M) ↔ _ from one845 M _]
    constructor
    · rintro ⟨a,b,_,_,h,f⟩
      obtain ⟨rfl,rfl⟩ := op_inj (M:=M) ((op845 _ _ _).mp f)
      exact h
    · exact fun h => ⟨_,_,i.ok,j.ok,h,(op845 _ _ _).mpr rfl⟩
  · simp [swap,e,valid_not_full u,Below]

theorem swapV {Γ : Type u} {A : Ctx M Γ} {x : Γ → M.obj} (d : V A x) :
    V A (fun a => swap M (x a)) :=
  V.ite (d.eq (V.const M.one)) (V.const (full M))
    (V.ite (d.eq (V.const (full M))) (V.const M.one) d)

/-- Internal image of all graph entries, retaining every key. -/
def recode (M : Model.{u}) (f : M.obj) :=
  let U := cup M (M.sUnion (M.sUnion f)) (M.pair M.one (full M))
  Cut M (M.power (M.power U)) (fun p => ∃ x y, M.atPair f x y ∧ p = M.ordered x (swap M y))

theorem recode_spec (f p : M.obj) :
    M.mem p (recode M f) ↔ ∃ x y, M.atPair f x y ∧ p = M.ordered x (swap M y) := by
  have d : D (base M) (fun p => ∃ x y, M.atPair f x y ∧ p = M.ordered x (swap M y)) := by
    unfold Sets.atPair
    apply D.ex; apply D.ex; apply D.and
    · fo
    apply V.eq; · fo
    apply V.ord; · fo
    exact swapV (V.last _)
  unfold recode
  dsimp only
  rw [cut_spec _ d]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨x,y,a,rfl⟩ := h
  have z : M.mem (M.pair x y) (M.sUnion f) :=
    (M.union_spec _ _).mpr ⟨_,a,(M.pair_spec _ _ _).mpr (.inr rfl)⟩
  apply tuple_bound
  · exact (mem_cup _ _ _).mpr (.inl ((M.union_spec _ _).mpr
      ⟨_,z,(M.pair_spec _ _ _).mpr (.inl rfl)⟩))
  apply (mem_cup _ _ _).mpr
  unfold swap
  split
  · exact .inr ((M.pair_spec _ _ _).mpr (.inr rfl))
  split
  · exact .inr ((M.pair_spec _ _ _).mpr (.inl rfl))
  exact .inl ((M.union_spec _ _).mpr ⟨_,z,(M.pair_spec _ _ _).mpr (.inr rfl)⟩)

theorem recode_at (f x v : M.obj) : IU845.At (recode M f) x (swap M v) ↔ M.atPair f x v := by
  rw [edge845,Sets.atPair,recode_spec]
  constructor
  · rintro ⟨a,b,g,e⟩
    obtain ⟨rfl,h⟩ := op_inj (M:=M) e
    obtain rfl := swap_inj.mp h
    exact g
  · exact fun e => ⟨_,_,e,rfl⟩

theorem recode_zero (f x : M.obj) : IU845.At (recode M f) x M.empty ↔ M.atPair f x M.empty :=
  by simpa only [swap_zero] using recode_at f x M.empty

theorem roundtrip {D R : M.obj → Prop} {f : M.obj} (p : IU845.Graph f D R) :
    recode M (recode M f) = f := by
  apply M.ext
  intro z; rw [recode_spec]
  constructor
  · rintro ⟨x,y,a,rfl⟩
    apply (recode_at _ _ _).mp
    rw [involution,edge845]; exact a
  · intro h
    obtain ⟨x,y,_,_,e⟩ := p.1 _ h
    obtain rfl := (op845 _ _ _).mp e
    exact ⟨x,swap M y,(edge845 _ _ _).mp ((recode_at _ _ _).mpr h),by rw [involution]⟩

end IU851.Join
