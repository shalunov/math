import RowCertificates1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {S T A V F N R w C z i r f : M.obj}

/-- Eliminate all restrictions needing the highest label simultaneously.
    Those that survive the deletion already ignore its slot. -/
theorem satisfy_step (tab : CertTable M X V F N A w R) (cal : Calculus M X V F)
    (mw : M.Map w A M.omega) (inj : M.InjOn w A) (sub : M.sub S A)
    (del : Removed M S z T) (hz : M.mem z S)
    (mr : M.Map r M.K X) (nf : Naming M F N r f)
    (hi : M.mem i M.K) (e : M.app f i = z) (top : MaxLevel M S i)
    (ih : Satisfiable M V F R T) : Satisfiable M V F R S := by
  intro B b h all
  have ts : M.sub T A := fun _ hx => sub _ (del.sub _ hx)
  obtain ⟨P,p⟩ := M.cut B (push R (M.env T))
    (fun s => ¬M.atPair (s 1) (s 2) (s 0)) (by sets16410)
  change ∀ D, M.mem D P ↔ M.mem D B ∧ ¬M.atPair R T D at p
  have pb : M.sub P B := fun _ hx => ((p _).mp hx).1
  obtain ⟨U,u,g,inside⟩ := merge_conditions (S := S) (w := w) (f := f) (r := r)
    cal (finite_sub pb b) (fun _ hx => h _ (pb _ hx)) (by
      intro D hd
      obtain ⟨a,n⟩ := (p _).mp hd
      have c := h _ a
      exact ((tab _ _ sub c).mp (all _ a)).special cal c mw inj sub del
        (fun v => n ((tab _ _ ts c).mpr v)) mr nf hi e top)
  obtain ⟨D,d,q⟩ := project_slot cal u mw T f
  have read : M.atPair R T D := (tab _ _ ts d).mpr
    ⟨r,f,mr,nf,g.project del sub hz mw inj mr nf hi e cal u q⟩
  obtain ⟨L,l⟩ := M.cut B (push R (M.env T))
    (fun s => M.atPair (s 1) (s 2) (s 0)) (by sets16410)
  change ∀ E, M.mem E L ↔ M.mem E B ∧ M.atPair R T E at l
  have lb : M.sub L B := fun _ hx => ((l _).mp hx).1
  obtain ⟨x,hx,hit⟩ := ih (M.adjoin L D) (finite_insert (finite_sub lb b))
    (fun _ hy => ((M.adjoin_iff _ _ _).mp hy).elim (fun a => h _ (lb _ a)) (fun a => a.symm ▸ d))
    (fun _ hy => ((M.adjoin_iff _ _ _).mp hy).elim (fun a => ((l _).mp a).2) (fun a => a.symm ▸ read))
  obtain ⟨y,hy,same⟩ := ((q _).mp (hit _ ((M.adjoin_iff _ _ _).mpr (.inr rfl)))).2
  obtain ⟨v,m,j,k⟩ := del.restore sub hz mw inj ((cal.space _).mp hx) (cal.semantics _ u _ hy) same
  have hv := (cal.space _).mpr m
  refine ⟨v,hv,?_⟩
  intro E he
  by_cases a : M.atPair R T E
  · obtain ⟨_,f',_,_,b'⟩ := (tab _ _ ts (h _ he)).mp a
    exact b'.2 _ _ (hit E ((M.adjoin_iff _ _ _).mpr (.inl ((l _).mpr ⟨he,a⟩)))) hv (k f')
  · exact inside _ ((p _).mpr ⟨he,a⟩) _ (g.2 _ _ hy hv j)

/-- Internal induction, valid for every internally finite set of names. -/
theorem satisfy_all (tab : CertTable M X V F N A w R) (cal : Calculus M X V F)
    (names : Alphabet M X F N) (a : M.sub A N) (ne : ∃ x, M.mem x V)
    (mw : M.Map w A M.omega) (inj : M.InjOn w A) (fin : FiniteSet M A) :
    Satisfiable M V F R A := by
  let ok n := ∀ S, M.sub S A → M.AtMost S n → Satisfiable M V F R S
  have all : ∀ n, M.mem n M.omega → ok n := by
    refine M.induct (push A (push V (push F (push R (M.env M.omega)))))
      (fun s => ∀ S, M.sub S (s 1) → M.AtMost S (s 0) →
        ∀ B, (∃ j, M.mem j (s 5) ∧ M.Equinum B j) → M.sub B (s 3) →
          (∀ C, M.mem C B → M.atPair (s 4) S C) →
          ∃ x, M.mem x (s 2) ∧ ∀ C, M.mem C B → M.mem x C) (by sets16410) ?_ ?_
    · change ok M.empty
      rintro S _ ⟨_,m,_⟩
      have e : S = M.empty := M.laws.ext _ _ fun _ =>
        ⟨fun h => (M.laws.empty_spec _ (m.2 _ h).1).elim,fun h => (M.laws.empty_spec _ h).elim⟩
      rw [e]
      exact satisfy_empty tab ne
    · intro n hn ih
      change ok n at ih
      change ok (M.succ n)
      intro S sub cap
      by_cases em : S = M.empty
      · subst S
        exact satisfy_empty tab ne
      obtain ⟨z,i,r,f,hz,hi,mr,nf,e,h⟩ := greatest_label names
        (finite_of_le cap (M.laws.infinity.1.2 _ hn)) (fun _ hs => a _ (sub _ hs)) em
      obtain ⟨T,t⟩ := M.cut S (M.env z) (fun s => s 0 ≠ s 1) (by sets16410)
      change Removed M S z T at t
      exact satisfy_step tab cal mw inj sub t hz mr nf hi e h
        (ih _ (fun _ hx => sub _ (t.sub _ hx))
          (delete_bound cap hz t.sub (fun hy => ((t _).mp hy).2 rfl)))
  obtain ⟨n,hn,b⟩ := fin
  exact all _ hn A (fun _ h => h) (small_of_equinum b)

end IU1796.History
