import IU851Sets
import IU823Functions
open IU16410 IU823FO
noncomputable section
namespace IU851
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

/-- For an increasing family, the first player scores y if a first move
covers it before any strictly earlier second move has covered it. -/
def score (s : M.obj) (p q : Fn M) (y : M.obj) :=
  ∃ k : N M, M.mem y (read M s (p k).v) ∧
    ∀ j : N M, j < k → ¬ M.mem y (read M s (q j).v)

def tally (Y s : M.obj) (p q : Fn M) := Cut M Y (score s p q)

theorem tally_mem (Y s : M.obj) {p q : Fn M} (hp : Inside p) (hq : Inside q)
    (y : M.obj) : M.mem y (tally Y s p q) ↔ M.mem y Y ∧ score s p q y := by
  obtain ⟨f,hf⟩ := hp
  obtain ⟨g,hg⟩ := hq
  rw [←hf.fun_eq,←hg.fun_eq]
  apply cut_spec
  unfold score
  fd

def admissiblePlay (Y W s z : M.obj) :=
  ∃ f g, z = M.ordered f g ∧ Graph (val M f) f ∧ Graph (val M g) g ∧
    M.mem (tally Y s (val M f) (val M g)) W

theorem def_play (Y W s : M.obj) :
    D (base M) (admissiblePlay (M:=M) Y W s) := by
  unfold admissiblePlay
  apply D.ex; apply D.ex; apply D.and
  · fd
  apply D.and
  · fg
  apply D.and
  · fg
  apply V.mem _ (V.const W)
  unfold tally Cut
  apply V.pick (V.const M.empty)
  unfold score
  fd

theorem tuple_bound {X x y : M.obj} (hx : M.mem x X) (hy : M.mem y X) :
    M.mem (M.ordered x y) (M.power (M.power X)) := by
  apply (M.power_spec _ _).mpr
  intro z hz
  rcases (M.pair_spec _ _ _).mp hz with rfl|rfl <;>
    apply (M.power_spec _ _).mpr <;> intro w hw <;>
    rcases (M.pair_spec _ _ _).mp hw with rfl|rfl <;> assumption

theorem table_bound {p : Fn M} {f : M.obj} (hf : Graph p f) :
    M.mem f (M.power (M.power (M.power M.omega))) := by
  apply (M.power_spec _ _).mpr
  intro z hz
  obtain ⟨i,rfl⟩ := (hf z).mp hz
  exact tuple_bound i.ok (p i).ok

theorem game (Y W s : M.obj) (ad : AD M) :
    ∃ u : Fn M, Inside u ∧
    ((∀ p q : Fn M, Inside p → Inside q →
      (∀ i, p i = u (cp i (history p q i))) → M.mem (tally Y s p q) W) ∨
     (∀ p q : Fn M, Inside p → Inside q →
      (∀ i, q i = u (cp (cp i (history p q i)) (p i))) → ¬ M.mem (tally Y s p q) W)) := by
  let B := M.power (M.power (M.power M.omega))
  obtain ⟨P,spec⟩ := sep (M.power (M.power B)) (def_play Y W s)
  have typed : ∀ z, M.mem z P → ∃ p q, pairPlay (M:=M) p q z := by
    intro z hz
    obtain ⟨f,g,e,u,v,_⟩ := ((spec z).mp hz).2
    exact ⟨_,_,f,g,u,v,e⟩
  have decode (p q : Fn M) (hp : Inside p) (hq : Inside q) :
      (∃ z, pairPlay p q z ∧ M.mem z P) ↔ M.mem (tally Y s p q) W := by
    constructor
    · rintro ⟨z,⟨a,b,ha,hb,rfl⟩,hz⟩
      obtain ⟨f,g,e,_,_,k⟩ := ((spec _).mp hz).2
      obtain ⟨rfl,rfl⟩ := op_inj (M:=M) e
      rwa [ha.fun_eq,hb.fun_eq] at k
    · intro k
      obtain ⟨a,ha⟩ := hp
      obtain ⟨b,hb⟩ := hq
      exact ⟨_,⟨_,_,ha,hb,rfl⟩,(spec _).mpr ⟨tuple_bound (table_bound ha) (table_bound hb),
        a,b,rfl,by rwa [ha.fun_eq],by rwa [hb.fun_eq],by rwa [ha.fun_eq,hb.fun_eq]⟩⟩
  rcases ad P typed with ⟨u,hu,t⟩|⟨u,hu,t⟩
  · exact ⟨u,hu,.inl fun p q hp hq he => (decode p q hp hq).mp
      ((t p q hp hq (by simpa using he)).mpr trivial)⟩
  · exact ⟨u,hu,.inr fun p q hp hq he h => (t p q hp hq (by simpa using he)).mp
      ((decode p q hp hq).mpr h)⟩

end IU851
