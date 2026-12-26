import IU844Cells
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c b D F G r t s p i j n k x d m H code S Z f y z u V T : M}
set_option maxHeartbeats 28000000
set_option maxRecDepth 7600

def Branch (w c S D code z T r f : M) : Prop :=
  Maps f w w ∧ ∀ n i s, n ∈ᵐ w → Cell w c S D code z T n r i s → PrefixEq s f i

def Travels (w c S D code z T r f F t : M) : Prop :=
  Branch w c S D code z T r f ∧ Route w c S D f F t

theorem FO.branch (w c S D code z T : M) : Internal₂ (Branch w c S D code z T) := by
  intro α r f hr hf
  unfold Branch
  repeat' first | apply FO.maps | apply FO.cell | apply FO.pref | in_step

theorem FO.travels (w c S D code z T : M) : Internal₄ (Travels w c S D code z T) := by
  intro α r f F t hr hf hF ht
  unfold Travels
  repeat' first | apply FO.branch | apply FO.route | in_step

theorem Cell.near (p : Cell w c S D code z T n r i s) (eq : PrefixEq r t n) :
    Cell w c S D code z T n t i s := by
  obtain ⟨ps,j,nj,es⟩ := p
  exact ⟨ps,j,nj.near eq,es⟩

namespace Forest
variable (a : Forest w c b S Z D code H z T)
include a

theorem extendsWord (nw : n ∈ᵐ w) (mw : m ∈ᵐ w) (rc : r ∈ᵐ c) (le : Sub n m)
    (p : Cell w c S D code z T n r i s) (q : Cell w c S D code z T m r d u) :
    Sub i d ∧ PrefixEq s u i := by
  let P := fun m => Sub n m → ∀ d u, Cell w c S D code z T m r d u → Sub i d ∧ PrefixEq s u i
  have dp : PredD (fun v : Fin 1 → M => P (v 0)) := by
    unfold P Sub
    repeat' first | apply FO.cell | apply FO.pref | in_step
  have base : ∀ l, n = l → ∀ d u, Cell w c S D code z T l r d u → Sub i d ∧ PrefixEq s u i := by
    rintro _ rfl d u h
    obtain ⟨rfl,rfl⟩ := a.unique nw rc p h
    exact ⟨.refl _,.refl _ _⟩
  refine a.zf.inductionOn a.hw P dp ?_ ?_ m mw le d u q
  · intro e he ne
    exact base e (a.zf.emptyUnique (fun x hx => he x (ne x hx)) he)
  · intro l v lw sv ih nv
    have vw := a.zf.smem a.hw lw sv
    rcases (a.zf.natLE a.hw nw vw).1 nv with lt|eq
    · intro d' u' h
      obtain ⟨j,t,c',_⟩ := a.cells lw rc
      obtain ⟨ij,st⟩ := ih ((a.zf.natLE a.hw nw lw).2 ((sv n).1 lt)) j t c'
      obtain ⟨l',jd⟩ := a.link lw sv rc c' h
      exact ⟨ij.trans (a.zf.transitiveNat a.hw h.1.2.1 j jd),st.trans (l'.2.1.shorten ij)⟩
    · exact base v eq

theorem travels (rc : r ∈ᵐ c) : ∃ f F t, Travels w c S D code z T r f F t := by
  let R := fun n x => ∃ i s, Cell w c S D code z T n r i s ∧ App s n x
  have dr : Internal₂ R := by
    intro α n x hn hx
    unfold R
    repeat' first | apply FO.cell | in_step
  have tot : ∀ n, n ∈ᵐ w → ∃! x, R n x := by
    intro n nw
    obtain ⟨i,s,cs,_⟩ := a.cells nw rc
    obtain ⟨x,sx⟩ := cs.1.2.2.1.1.total cs.1.1
    refine ⟨x,⟨i,s,cs,sx⟩,?_⟩
    rintro y ⟨j,t,ct,ty⟩
    obtain ⟨rfl,rfl⟩ := a.unique nw rc cs ct
    exact cs.1.2.2.1.1.unique ty sx
  obtain ⟨f,gf,rep⟩ := a.zf.graphOf _ w dr tot
  have mf : Maps f w w := by
    refine ⟨gf,?_⟩
    intro n x _ fx
    obtain ⟨_,i,s,cs,sx⟩ := (rep n x).1 fx
    exact cs.1.2.2.1.2 n x cs.1.1 sx
  obtain ⟨F,t,run⟩ := a.runs f mf
  refine ⟨f,F,t,⟨mf,?_⟩,run⟩
  intro n i s nw cs j ji x
  have jw := a.zf.natSub a.hw cs.1.2.1 j ji
  obtain ⟨d,u,cu,_⟩ := a.cells jw rc
  have su : App s j x ↔ App u j x := by
    rcases a.zf.comparable a.hw nw jw with h|h
    · exact (a.extendsWord nw jw rc h cs cu).2 j ji x
    · exact ((a.extendsWord jw nw rc h cu cs).2 j cu.1.1 x).symm
  refine ⟨fun sx => (rep j x).2 ⟨jw,d,u,cu,su.1 sx⟩,?_⟩
  intro fx
  obtain ⟨_,d',u',cu',ux⟩ := (rep j x).1 fx
  obtain ⟨rfl,rfl⟩ := a.unique jw rc cu cu'
  exact su.2 ux

theorem sameStop {a' b' : M} (nw : n ∈ᵐ w) (p : Cell w c S D code z T n r i s)
    (u : Travels w c S D code z T r f F a') (v : Travels w c S D code z T t y G b')
    (eq : PrefixEq r t n) : PrefixEq F G i ∧ PrefixEq a' b' i := by
  have sf := u.1.2 n i s nw p
  have sy := v.1.2 n i s nw (p.near eq)
  exact a.toArena.agree u.2 v.2 p.1.2.1 (sf.symm.trans sy)

end Forest
end IU844
