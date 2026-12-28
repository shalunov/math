import PointReceive1636

/-! Sharp internal minimum for the variety of all semigroups with zero,
even against arbitrary semigroups with the reduct embedding. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632 IU1645
open IU.Root.Ch17.JointGroups.Boundary
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] {U : Ultra A}
    {p : A} {α : Ordinal.{0}} {H : Name A}

theorem lift_zero_cover (E : Hosts.Semi.Theory A)
    (h : ∀ V : Ultra A, V.holds p → ZeroCovers (ordinal V α) (obj V H)) :
    (Hosts.Semi.external E).Cover α p := by
  let i (j : α.ToType) : Name A := check (ordLabel α j)
  have each (j : α.ToType) : ∃ (N : Hosts.Semi A) (X G J : Name A),
      CodedSemi N p X G J ∧ ∀ V : Ultra A, V.holds p →
        SemiRow (obj V H) (obj V (i j)) (obj V X) (obj V G) (obj V J) := by
    have hi (V : Ultra A) : obj V (i j) ∈ obj V (oname α) := V.up ((ordinal_list α).entry j) V.top
    obtain ⟨X,G,J,row⟩ := choose_row (i j) (fun V hv => (h V hv).1) hi
    obtain ⟨N,m⟩ := code_host p X G J fun V hv => (row V hv).2
    exact ⟨N,X,G,J,m,row⟩
  choose N X G J m row using each
  refine ⟨N,fun j => (m j).laws p,?_⟩
  intro q hq le M guest
  change Hosts.Semi A at M
  obtain ⟨o,law⟩ := (show ∃ o, M.Models q E o from guest)
  obtain ⟨T,t⟩ := point_graph M
  have hit (V : Ultra A) (v : V.holds q) : ∃ z ∈ ordinal V α,
      Received (obj V H) (obj V (pointSet M)) (obj V T) z :=
    (h V (V.up le v)).2 _ _ _ (point_zero law v (t q law.toLaws V v))
  obtain ⟨r,hr,rq,j,b⟩ := choose_receiver hq hit
  let S (V : Ultra A) (l : Obj V) :=
    MapsMul l (obj V (pointSet M)) (obj V (X j)) (obj V T) (obj V (G j))
  obtain ⟨L,e⟩ := Local.select (S := S) fun l =>
    SectionName.maps_mul l (pointSet M) (X j) T (G j)
  have host (V : Ultra A) (v : V.holds r) : S V (obj V L) :=
    e V (row_receives (h V (V.up (rq.trans le) v)).1
      (row j V (V.up (rq.trans le) v)) (b V v))
  have k := (law.restrict rq).toLaws
  exact ⟨r,hr,rq,j,(m j).embedding (rq.trans le) k (t r k) host⟩

theorem zero_shorter {E : Hosts.Semi.Theory A} (h : (Hosts.Semi.external E).Exact theta)
    (U : Ultra A) : ∀ I ∈ card U theta, ¬ ∃ H, ZeroCovers I H := by
  let S (V : Ultra A) (I : Obj V) := ¬ ∃ H, ZeroCovers I H
  refine (ordinal_list theta.ord).every (S := S) ?_ ?_ U
  · intro i
    unfold S
    exact (Local.ex fun w => SectionName.zero_covers i w).neg
  · intro j V cover
    obtain ⟨H,b⟩ := cover
    obtain ⟨g,rfl⟩ := onto V H
    obtain ⟨p,k⟩ := SectionName.zero_covers (tag j) g
    have hp : ⊥ < p := bot_lt_iff_ne_bot.mpr fun e => V.bot (V.up e.le ((k V).mp b))
    apply h.shorter j.toOrd.val j.toOrd.property p hp
    apply lift_zero_cover (H := g)
    intro W hw
    exact (k W).mpr (W.up le_rfl hw)

theorem fails_empty : ¬ TripleLaw.{0} ∅ := by
  intro law
  have h := law ℕ (fun _ e => (Set.notMem_empty _ e).elim) 1 1 1
  simp only [one_mul,one_ne_zero] at h

theorem zero_exact {L : Hosts.Ladder} {W : Name A} (c : Hosts.Cases L W)
    (a : Arithmetic U) : ZeroExact U :=
  ⟨zero_upper a,zero_shorter ((c.checked_equations ∅).2 fails_empty) U⟩
end IU.Model1636.Extension
