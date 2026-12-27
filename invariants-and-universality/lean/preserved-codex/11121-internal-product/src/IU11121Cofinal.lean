import IU11121IncreasingOpen
/-! Cut addition commutes with synchronized increasing unions. -/
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}
noncomputable section
variable {A B C : N V}

def Limit (V : ZFCModel.{0}) (a : N V → V.obj) (x : V.obj) :=
  (∀ i k, i ≤ k → V.sub (a i) (a k)) ∧ ∀ q, V.mem q x ↔ ∃ i, V.mem q (a i)

variable {α β γ : N V → V.obj}

theorem limit_sub (h : Limit V α x) (i : N V) : V.sub (α i) x :=
  fun q m => (h.2 q).mpr ⟨i,m⟩

theorem limit_null (h : Limit V α x) (e : x = V.empty) (i : N V) : α i = V.empty :=
  empty_bound (V := V) (e ▸ limit_sub h i)

theorem limit_ext (h : Limit V α x) (g : Limit V β y) (e : ∀ i, α i = β i) : x = y := by
  apply V.laws.ext
  intro q
  rw [h.2,g.2]
  exact exists_congr fun i => by rw [e i]

theorem limit_pos (h : Limit V α x) (e : x ≠ V.empty) :
    ∃ i, ∀ k, i ≤ k → α k ≠ V.empty := by
  obtain ⟨q,m⟩ := inhabited_of_ne (V := V) e
  obtain ⟨i,l⟩ := (h.2 _).mp m
  exact ⟨i,fun k ik eq => V.laws.empty_spec q (eq ▸ h.1 i k ik _ l)⟩

theorem limit_choice (h : Limit V α x) (m : V.mem q x ∨ q = V.ordered V.empty V.one) :
    ∃ i, ∀ k, i ≤ k → V.mem q (α k) ∨ q = V.ordered V.empty V.one := by
  rcases m with m|m
  · obtain ⟨i,l⟩ := (h.2 _).mp m
    exact ⟨i,fun k ik => .inl (h.1 i k ik _ l)⟩
  · exact ⟨0,fun _ _ => .inr m⟩

theorem limit_add (h : Limit V α x) (g : Limit V β y) (d : Limit V γ t)
    (ad : ∀ i, Add V.toSets (α i) (β i) (γ i)) : Add V.toSets x y t := by
  by_cases ex : x = V.empty
  · refine .inl ⟨ex,limit_ext g d ?_⟩
    intro i
    rcases ad i with l|l|l
    · exact l.2
    · exact l.1.trans ((limit_null h ex i).symm.trans l.2)
    · exact (l.1 (limit_null h ex i)).elim
  by_cases ey : y = V.empty
  · refine .inr (.inl ⟨ey,limit_ext h d ?_⟩)
    intro i
    rcases ad i with l|l|l
    · exact l.1.trans ((limit_null g ey i).symm.trans l.2)
    · exact l.2
    · exact (l.2.1 (limit_null g ey i)).elim
  obtain ⟨i,hi⟩ := limit_pos h ex
  obtain ⟨j,hj⟩ := limit_pos g ey
  let n := max i j
  have rule (k) (nk : n ≤ k) := ((ad k).resolve_left
    (fun a => hi k ((le_max_left i j).trans nk) a.1)).resolve_left
    (fun a => hj k ((le_max_right i j).trans nk) a.1)
  refine .inr (.inr ⟨ex,ey,fun e => (rule n le_rfl).2.2.1 (limit_null d e n),?_⟩)
  intro q
  rw [d.2]
  constructor
  · rintro ⟨m,hm⟩
    let k := max n m
    obtain ⟨pq,p,r,s,a,b,l,lt⟩ := ((rule k (le_max_left _ _)).2.2.2 q).mp
      (d.1 m k (le_max_right _ _) q hm)
    exact ⟨pq,p,r,s,a.imp_left (limit_sub h k p),b.imp_left (limit_sub g k r),l,lt⟩
  · rintro ⟨pq,p,r,s,a,b,l,lt⟩
    obtain ⟨m,hm⟩ := limit_choice h a
    obtain ⟨v,hv⟩ := limit_choice g b
    let k := max n (max m v)
    exact ⟨k,((rule k (le_max_left _ _)).2.2.2 q).mpr ⟨pq,p,r,s,
      hm k ((le_max_left m v).trans (le_max_right _ _)),
      hv k ((le_max_right m v).trans (le_max_right _ _)),l,lt⟩⟩

theorem field_limit (sp : Space V j x) (l : Ledger V j x c f) (out : Outer V c f a t)
    (m : V.Map p V.omega c) (inc : Inc V.toSets p) (un : UnionSeq V.toSets p a) :
    Limit V (fun n => V.app f (V.app p n.val)) t := by
  refine ⟨fun i k ik => score_mono sp l (m.2 _ i.num).1 (m.2 _ k.num).1 ?_,?_⟩
  · rcases ik.eq_or_lt with e|lt
    · subst i
      exact fun _ h => h
    · exact inc_all (V := V) m inc k.num (N.lt.mp lt)
  · intro q
    exact (open_cost sp l out m inc un q).trans ⟨fun ⟨n,hn,h⟩ => ⟨⟨n,hn⟩,h⟩,
      fun ⟨n,h⟩ => ⟨_,n.num,h⟩⟩

end
end IU11121.ProductSpace

