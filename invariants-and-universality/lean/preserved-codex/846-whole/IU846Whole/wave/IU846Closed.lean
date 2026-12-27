import IU846TraceForm

/-! Bind to the old least-closed-family quantifier by an actual set in the
same structure. The third powerset bound is the original graph bound. -/
open FirstOrder FirstOrder.Language IU841 IU841.Link
open IU822Internal (mem binary turingLe)
open IU822Internal.Oracle
namespace IU846.Machine
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K t x : M}

theorem internalTable (z : d.ZF) (bt : binary t) :
    ∃ C, closed C ∧ mem t C ∧
      ∀ f, mem f C ↔ partialGraph f ∧ ∃ e, d.N e ∧ traced z t e f := by
  have : Nonempty M := ⟨d.z⟩
  obtain ⟨B,bound⟩ := graph_bound (zf822 z) (omega822 z)
  let P (f : M) := partialGraph f ∧ ∃ e, d.N e ∧ traced z t e f
  obtain ⟨C,ec⟩ := (zf842 z).sep B P (by tfm)
  have iffC (f : M) : mem f C ↔ P f := (memDef f C).trans ((ec f).trans
    ⟨And.right,fun a => ⟨(memDef _ _).mp (bound _ a.1),a⟩⟩)
  have base (f : M) (pf : partialGraph f) (k : ℕ) (hk : k < 9)
      (act : action t (ap d.z) d.z d.z f k) : mem f C := by
    obtain ⟨e,ne,st⟩ := stampExists z k z.inductiveNat.1 z.inductiveNat.1
    exact (iffC _).mpr ⟨pf,e,ne,augment (emptyTable z t) ⟨d.z,d.z,k,hk,st,act⟩⟩
  refine ⟨C,?_,base t (binary_partialGraph (zf822 z) bt) 0 (by decide) rfl,iffC⟩
  refine ⟨?_,?_,?_⟩
  · rintro f (a|a|a|a)
    · exact base f a.1 1 (by decide) a
    · exact base f a.1 2 (by decide) a
    · exact base f a.1 3 (by decide) a
    · exact base f a.1 4 (by decide) a
  · intro f g u fc _ gc _ act
    obtain ⟨_,i,ni,A,ta,ia⟩ := (iffC _).mp fc
    obtain ⟨_,j,nj,D,td,jd⟩ := (iffC _).mp gc
    obtain ⟨H,th,ah,dh⟩ := mergeTables ta td
    have build (k : ℕ) (hk : k < 9) (pu : partialGraph u)
        (p : action t (ap H) i j u k) : mem u C := by
      obtain ⟨e,ne,st⟩ := stampExists z k ni nj
      exact (iffC _).mpr ⟨pu,e,ne,augment th ⟨i,j,k,hk,st,p⟩⟩
    rcases act with a|a|a
    · exact build 5 (by decide) a.1 ⟨f,g,apSub ah ia,apSub dh jd,a⟩
    · exact build 6 (by decide) a.1 ⟨f,g,apSub ah ia,apSub dh jd,a⟩
    · exact build 7 (by decide) a.1 ⟨f,g,apSub ah ia,apSub dh jd,a⟩
  · intro f g fc _ r
    obtain ⟨_,i,ni,A,ta,ia⟩ := (iffC _).mp fc
    obtain ⟨e,ne,st⟩ := stampExists z 8 ni z.inductiveNat.1
    exact (iffC _).mpr ⟨r.1,e,ne,augment ta
      ⟨i,d.z,8,by decide,st,⟨f,ia,r⟩⟩⟩

theorem programFor (z : d.ZF) (xt : turingLe x t) :
    ∃ e, d.N e ∧ traced z t e x := by
  obtain ⟨C,hc,tc,iffC⟩ := internalTable z xt.2.1
  exact ((iffC _).mp (xt.2.2 C hc tc)).2

end IU846.Machine
