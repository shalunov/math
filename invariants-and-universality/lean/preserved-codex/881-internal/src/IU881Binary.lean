import IU881Converse
/-! Binary intersections of the consumer's conull tests, internally at
every precision. At the bottom level an accepted word would have two
successors injecting into the singleton P(0). -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000


def tag (M : Model.{u}) (x i : M.obj) := M.sUnion (M.pair x (M.pair i i))
theorem tag_mem {x y i : M.obj} :
    M.mem y (tag M x i) ↔ M.mem y x ∨ y = i := by
  unfold tag; rw [M.union_spec]
  constructor
  · rintro ⟨a,ha,h⟩
    rcases (M.pair_spec _ _ _).mp ha with rfl|rfl
    · exact .inl h
    · exact .inr (((M.pair_spec _ _ _).mp h).elim id id)
  · rintro (h|rfl)
    · exact ⟨x,(M.pair_spec _ _ _).mpr (.inl rfl),h⟩
    · exact ⟨_,(M.pair_spec _ _ _).mpr (.inr rfl),(M.pair_spec _ _ _).mpr (.inl rfl)⟩

theorem tag_sub {x : M.obj} {i : N M} (hx : M.sub x i.v) :
    M.sub (tag M x i.v) (S i).v := by
  intro y hy
  rcases tag_mem.mp hy with h|rfl
  · exact (tag_mem (M:=M)).mpr (.inl (hx y h))
  · exact next _

theorem lift_sub {x : M.obj} {i : N M} (hx : M.sub x i.v) :
    M.sub x (S i).v := fun y hy => (tag_mem (M:=M)).mpr (.inl (hx y hy))

theorem tag_ne {x y : M.obj} {i : N M} (hy : M.sub y i.v) :
    tag M x i.v ≠ y := by
  rintro rfl
  exact ir i (hy _ (tag_mem.mpr (.inr rfl)))

theorem tag_inj {x y : M.obj} {i : N M} (hx : M.sub x i.v) (hy : M.sub y i.v)
    (e : tag M x i.v = tag M y i.v) : x = y := by
  apply M.ext; intro t
  have hn (z) (h : M.sub z i.v) (ht : M.mem t z) : t ≠ i.v :=
    fun he => ir i (show M.mem i.v i.v from he ▸ h _ ht)
  have h : M.mem t x ∨ t = i.v ↔ M.mem t y ∨ t = i.v := by
    rw [← tag_mem (M:=M),← tag_mem (M:=M),e]
  exact ⟨fun a => (h.mp (.inl a)).resolve_right (hn x hx a),
    fun a => (h.mpr (.inl a)).resolve_right (hn y hy a)⟩

theorem seen_next {O x : M.obj} {n : N M} (h : seen M O x n) :
    seen M O x (S n) ∧ seen M O (tag M x n.v) (S n) := by
  obtain ⟨hx,i,hi,s,hs,ss,e⟩ := h
  have j := ll hi (le_of_lt (next n))
  refine ⟨⟨lift_sub hx,i,j,s,hs,ss,e⟩,tag_sub hx,i,j,s,hs,ss,?_⟩
  intro k hk
  have ne : k ≠ n.v := by
    rintro rfl
    exact nlt hi (show n < i from hk)
  rw [tag_mem,or_iff_left ne,e k hk]

theorem seen_bottom {O : M.obj} {k : N M} (h : budget M O (S k)) (x : M.obj) :
    ¬ seen M O x k := by
  intro e
  obtain ⟨f,u,j⟩ := h 0
  rw [p0] at u j
  have z (w) (hw : seen M O w (S k)) : read M f w = M.empty :=
    M.ext _ _ fun t => ⟨u w hw t,fun ht => (M.empty_spec _ ht).elim⟩
  obtain ⟨a,b⟩ := seen_next e
  exact tag_ne e.1 (j _ _ b a ((z _ b).trans (z _ a).symm))

def cup (M : Model.{u}) (O P : M.obj) := M.sUnion (M.pair O P)
theorem cup_mem {O P t : M.obj} : M.mem t (cup M O P) ↔ M.mem t O ∨ M.mem t P := by
  unfold cup; rw [M.union_spec]
  constructor
  · rintro ⟨a,ha,h⟩
    rcases (M.pair_spec _ _ _).mp ha with rfl|rfl
    · exact .inl h
    · exact .inr h
  · exact fun h => h.elim (fun u => ⟨O,(M.pair_spec _ _ _).mpr (.inl rfl),u⟩)
      (fun u => ⟨P,(M.pair_spec _ _ _).mpr (.inr rfl),u⟩)

theorem seen_cases {O P x : M.obj} {n : N M} (h : seen M (cup M O P) x n) :
    seen M O x n ∨ seen M P x n := by
  obtain ⟨hx,i,hi,s,hs,h⟩ := h
  exact (cup_mem.mp hs).elim (fun a => .inl ⟨hx,i,hi,s,a,h⟩)
    (fun a => .inr ⟨hx,i,hi,s,a,h⟩)

theorem budget_union {O P : M.obj} {k : N M} (h : budget M O (S k))
    (l : budget M P (S k)) : budget M (cup M O P) k := by
  intro m
  rcases casesN m with rfl|⟨i,rfl⟩
  · rw [p0]
    have e (x) (hx : seen M (cup M O P) x k) : False :=
      (seen_cases hx).elim (seen_bottom h x) (seen_bottom l x)
    exact ⟨M.empty,fun x hx => (e x hx).elim,fun x _ hx => (e x hx).elim⟩
  rw [ps,← sp]
  obtain ⟨f,hf,jf⟩ := h i
  obtain ⟨g,hg,jg⟩ := l i
  let n := plus (S k) i
  let a := fun x => if seen M O x n then read M f x else tag M (read M g x) i.v
  have d : V (base M) a := by
    unfold a tag
    apply V.ite (seenD (V.const _) (V.root M) (Num.const _)) <;> fo
  let mrg := graphOn M (M.power n.v) a
  have e (x) (hx : seen M (cup M O P) x n) : read M mrg x = a x :=
    rd_graph d ((M.power_spec _ _).mpr hx.1)
  refine ⟨mrg,fun x hx => ?_,fun x y hx hy eq => ?_⟩
  · rw [e _ hx]
    unfold a; split
    next ex => exact lift_sub (hf _ ex)
    next ex => exact tag_sub (hg _ ((seen_cases hx).resolve_left ex))
  · rw [e _ hx,e _ hy] at eq
    unfold a at eq
    split at eq <;> rename_i ex <;> split at eq <;> rename_i ey
    · exact jf _ _ ex ey eq
    · exact (tag_ne (hf _ ex) eq.symm).elim
    · exact (tag_ne (hf _ ey) eq).elim
    · have px := (seen_cases hx).resolve_left ex
      have py := (seen_cases hy).resolve_left ey
      exact jg _ _ px py (tag_inj (hg _ px) (hg _ py) eq)

theorem Fair.inter {p q : Real M → Prop} (h : Fair M p) (g : Fair M q) :
    Fair M fun z => p z ∧ q z := by
  intro k
  obtain ⟨O,ho,u⟩ := h (S k)
  obtain ⟨P,hp,v⟩ := g (S k)
  refine ⟨_,budget_union ho hp,fun z hn => ?_⟩
  by_cases e : p z
  · obtain ⟨n,s,hs,w⟩ := v z fun a => hn ⟨e,a⟩
    exact ⟨n,s,cup_mem.mpr (.inr hs),w⟩
  · obtain ⟨n,s,hs,w⟩ := u z e
    exact ⟨n,s,cup_mem.mpr (.inl hs),w⟩

theorem fair_true (M : Model.{u}) : Fair M (fun _ => True) := by
  have e (x : M.obj) (n : N M) : ¬ seen M M.empty x n := by
    rintro ⟨_,_,_,_,h,_⟩; exact M.empty_spec _ h
  exact fun _ => ⟨M.empty,fun _ => ⟨M.empty,fun _ h => (e _ _ h).elim,
    fun _ _ h => (e _ _ h).elim⟩,fun _ hn => (hn trivial).elim⟩
end IU881
