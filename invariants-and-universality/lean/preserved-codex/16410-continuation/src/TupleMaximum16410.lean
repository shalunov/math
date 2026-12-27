import TupleGroup16410
/-! A maximum for an internally finite family of cuts. There is no external
enumeration of the support or external completeness assumption. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
namespace IU16410.Stage
open ZFCModel DouchaRoster
variable {M : ZFCModel.{0}} {x y p i j : M.obj}

theorem finite_best (M : ZFCModel.{0}) (R : M.obj → M.obj → Prop)
    (form : DP (bindC (bindC (singleC M))) (fun x => R x.1.2 x.2))
    (total : ∀ a b, R a b ∨ R b a)
    (trans : ∀ a b c, R a b → R b c → R a c)
    {F} (h : FiniteSet M F) : ∃ p, ∀ i, M.mem i F → R p i := by
  obtain ⟨T,t⟩ := M.defineRel F F R form
  have refl (i) := (total i i).elim id id
  have claim (n : M.N) : ∀ U, M.sub U F → M.Equinum U n.val →
      U=M.empty ∨ ∃ p, M.mem p F ∧ ∀ i, M.mem i U → M.atPair T p i := by
    refine N.ind (P := fun n => ∀ U, M.sub U F → M.Equinum U n.val →
      U=M.empty ∨ ∃ p, M.mem p F ∧ ∀ i, M.mem i U → M.atPair T p i)
      (by ev16410) (fun _ _ z => .inl (empty_count z)) ?_ n
    intro n ih U u q
    obtain ⟨a,B,ha,e,b⟩ := remove_point (n := n) q
    have sa := u _ ha
    have sub : M.sub B F := fun z m => u _ ((b z).mpr (.inl m))
    right
    rcases ih B sub e with h|⟨p,hp,f⟩
    · refine ⟨a,sa,fun i l => ?_⟩
      rcases (b i).mp l with m|rfl
      · rw [h] at m; exact (M.laws.empty_spec i m).elim
      exact (t.2 _ _ sa sa).mpr (refl _)
    rcases total p a with ab|ba
    · refine ⟨p,hp,fun i l => ?_⟩
      rcases (b i).mp l with m|rfl
      · exact f _ m
      exact (t.2 _ _ hp sa).mpr ab
    · refine ⟨a,sa,fun i l => ?_⟩
      rcases (b i).mp l with m|rfl
      · exact (t.2 _ _ sa (sub _ m)).mpr
          (trans a p i ba ((t.2 _ _ hp (sub _ m)).mp (f _ m)))
      exact (t.2 _ _ sa sa).mpr (refl _)
  obtain ⟨n,m,e⟩ := h
  rcases claim ⟨n,m⟩ F (fun _ a => a) e with eq|⟨p,hp,k⟩
  · rw [eq];exact ⟨M.empty,fun i u => (M.laws.empty_spec i u).elim⟩
  exact ⟨p,fun i hi => (t.2 _ _ hp hi).mp (k _ hi)⟩

namespace Family
variable (D : Family M)

def Ball (x y p : M.obj) (q : Radius M) :=
  M.mem p D.I → q.small (cut M p) (M.ev x p) (M.ev y p)

def Worst (x y i j : M.obj) := ∀ q : Radius M, D.Ball x y i q → D.Ball x y j q

theorem worst_def (x y : M.obj) :
    DP (bindC (bindC (singleC M))) (fun z => D.Worst x y z.1.2 z.2) := by
  let P (i j : M.obj) := ∀ a b, IsRadius M M.omega M.empty a b →
    (M.mem i D.I → M.atPair (cut M i) (M.ordered (M.ev x i) (M.ev y i)) (M.ordered a b)) →
    M.mem j D.I → M.atPair (cut M j) (M.ordered (M.ev x j) (M.ev y j)) (M.ordered a b)
  have h : DP (bindC (bindC (singleC M))) (fun z => P z.1.2 z.2) := by
    unfold P IsRadius Ne
    stage16410
  exact h.congr fun _ =>
    ⟨fun l q => l _ _ (radius_valid q),fun l _ _ q => l (actual_radius q)⟩

variable {D}

theorem ball_upper (a : D.Good x) (b : D.Good y) {q r : Radius M}
    (l : q.le r) (u : D.Ball x y p q) : D.Ball x y p r := by
  intro h
  obtain ⟨G,_,d,_,_,_,m⟩ := D.decode_at h
  exact m.upper _ _ (d ▸ a.2.1 _ h) (d ▸ b.2.1 _ h) _ _ l (u h)

theorem worst_total (a : D.Good x) (b : D.Good y) (i j : M.obj) :
    D.Worst x y i j ∨ D.Worst x y j i := by
  by_cases h : D.Worst x y i j
  · exact Or.inl h
  right
  intro q u
  apply Classical.byContradiction
  intro no
  apply h
  intro r v
  rcases SINMetric.radius_le_total q r with le|le
  · exact ball_upper a b le u
  exact (no (ball_upper a b le v)).elim

theorem worst_attained (a : D.Good x) (b : D.Good y) :
    ∃ p, ∀ q : Radius M, (∀ i, D.Ball x y i q) ↔ D.Ball x y p q := by
  obtain ⟨F,fin,e⟩ := D.support_pair a b
  obtain ⟨p,r⟩ := finite_best M (D.Worst x y) (D.worst_def x y) (worst_total a b)
    (fun _ _ _ ij jk q g => jk q (ij q g)) fin
  refine ⟨p,fun q => ⟨fun g => g p,fun g i h => ?_⟩⟩
  by_cases m : M.mem i F
  · exact r _ m q g h
  obtain ⟨G,_,d,_,_,_,t⟩ := D.decode_at h
  obtain ⟨u,v⟩ := e i h m
  rw [v,←u]
  exact t.diag _ (d ▸ a.2.1 i h) _

theorem all_finite (a : D.Good x) (b : D.Good y) : ∃ q : Radius M, ∀ p, D.Ball x y p q := by
  obtain ⟨p,r⟩ := worst_attained a b
  by_cases h : M.mem p D.I
  · obtain ⟨G,_,d,_,_,_,t⟩ := D.decode_at h
    obtain ⟨q,l⟩ := t.finite _ _ (d ▸ a.2.1 _ h) (d ▸ b.2.1 _ h)
    exact ⟨q,(r q).mpr (fun _ => l)⟩
  exact ⟨Radius.frac (M := M) (a := 1) (b := 1) zero_lt_one zero_lt_one,
    (r _).mpr (fun u => (h u).elim)⟩

theorem all_rounded (a : D.Good x) (b : D.Good y) {q : Radius M}
    (f : ∀ p, D.Ball x y p q) :
    ∃ r : Radius M, r.le q ∧ ¬q.le r ∧ ∀ p, D.Ball x y p r := by
  obtain ⟨p,k⟩ := worst_attained a b
  by_cases h : M.mem p D.I
  · obtain ⟨G,_,d,_,_,_,t⟩ := D.decode_at h
    obtain ⟨r,l,u,v⟩ := t.rounded _ _ (d ▸ a.2.1 _ h) (d ▸ b.2.1 _ h) q (f _ h)
    exact ⟨r,l,u,(k r).mpr (fun _ => v)⟩
  let r := Radius.frac q.tp (add_pos q.bp q.bp)
  have lt : r.topN*q.botN < q.topN*r.botN := by
    change q.topN*q.botN < q.topN*(q.botN+q.botN)
    rw [mul_add]
    exact lt_add_of_pos_right _ (mul_pos q.tp q.bp)
  exact ⟨r,(r.cmp q).mpr lt.le,fun t => lt.not_ge ((q.cmp r).mp t),
    (k _).mpr (fun u => (h u).elim)⟩

end Family
end IU16410.Stage
