import IU1712Walks
/-! Bridge the actual public graph, valency and forest embedding predicates. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 2700000
noncomputable section
universe u
namespace IU1712.Join
open IUActualGroundForcing MixedBV.Ground MixedBV.Ground.Relative ZFSet
open IU1712.Code
variable {N L X Y Z D H K I E F T x y z a b : ZFSet.{u}} {m : Arrow}

variable (U : Space N) (B : FiniteFrame N)

def kind : Arrow → Kind
  | .ordinary => .ordinary
  | .valency => .valency
  | .forest => .forest

theorem shapeIff : Shape X D ↔ Relative.Simple X D := by
  constructor
  · refine fun d => ⟨d.1,fun x hx => ⟨fun e => (d.2 _ hx _ hx e).1 rfl,
      fun y hy => ⟨fun e => (d.2 _ hx _ hy e).2,fun e => (d.2 _ hy _ hx e).2⟩⟩⟩
  · exact fun d => ⟨d.1,fun x hx y hy e => ⟨fun k => (d.2 _ hx).1 (k ▸ e),
      ((d.2 _ hx).2 _ hy).mp e⟩⟩

include U in
theorem around (hX : X ∈ N) (hd : D ∈ N) (hx : x ∈ X) : ∃ C ∈ N, Neighbors X D x C := by
  have hv := two (U.down hX hx) hd
  obtain ⟨C,hc,r⟩ := select U hX hv (Test.edge U (parameter hv 0) input (parameter hv 1))
  exact ⟨C,hc,fun z hz => ((r z).mp hz).1,fun z hz => (r z).trans (and_iff_right hz)⟩

include U in
theorem capIff (hl : L ∈ N) (hX : X ∈ N) (hd : D ∈ N) :
    Code.Cap N L X D ↔ Relative.Cap N L X D := by
  constructor
  · intro h x hx
    obtain ⟨a,ha,F,hf,f,b⟩ := h _ hx
    obtain ⟨C,hc,c⟩ := around U hX hd hx
    exact ⟨C,hc,a,ha,c,toBelow U hc (U.down hl ha) ⟨F,hf,f,fun z hz =>
      b _ (c.1 _ hz) ((c.2 _ (c.1 _ hz)).mp hz)⟩⟩
  · intro h x hx
    obtain ⟨C,_,a,ha,c,b⟩ := h _ hx
    obtain ⟨F,hf,f,k⟩ := toInto b
    exact ⟨a,ha,F,hf,f,fun z hz e => k _ ((c.2 _ hz).mpr e)⟩

include B U in
theorem legalIff (m : Arrow) (hl : L ∈ N) (hX : X ∈ N) (hd : D ∈ N) :
    Guest N (kind m) L X D ↔ Legal m N omega L X D ∧ Below N X L := by
  have g : LowGraph N L X D ↔ (Shape X D ∧ Code.Cap N L X D) ∧ Below N X L := by
    unfold LowGraph BoundedGraph
    rw [← shapeIff,← capIff U hl hX hd]
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
  cases m with
  | ordinary | valency =>
    exact g.trans ⟨fun h => ⟨⟨h.1.1,h.1.2,rfl⟩,h.2⟩,fun h => ⟨⟨h.1.1,h.1.2.1⟩,h.2⟩⟩
  | forest =>
    change LowGraph N L X D ∧ Acyclic N X D ↔ _
    rw [g,← leafTest B]
    exact ⟨fun h => ⟨⟨h.1.1.1,h.1.1.2,h.2⟩,h.1.2⟩,
      fun h => ⟨⟨⟨h.1.1,h.1.2.1⟩,h.2⟩,h.1.2.2⟩⟩

theorem hostIff : Host N (kind m) L X D ↔ Guest N (kind m) L X D := by cases m <;> rfl

include U in
theorem backIff (hX : X ∈ N) (hd : D ∈ N) (hY : Y ∈ N) (hh : H ∈ N)
    (hx : x ∈ X) (hy : y ∈ Y) :
    Back N X D x Y H y ↔ ∃ A ∈ N, ∃ C ∈ N, Neighbors X D x A ∧ Neighbors Y H y C ∧ Below N C A := by
  constructor
  · rintro ⟨R,hr,r,g⟩
    obtain ⟨A,ha,p⟩ := around U hX hd hx
    obtain ⟨C,hc,q⟩ := around U hY hh hy
    refine ⟨A,ha,C,hc,p,q,toBelow U hc ha ⟨R,hr,r,?_⟩⟩
    intro w hw
    obtain ⟨z,hz,e,t⟩ := g _ (q.1 _ hw) ((q.2 _ (q.1 _ hw)).mp hw)
    exact ⟨z,(p.2 _ hz).mpr e,t⟩
  · rintro ⟨A,_,C,_,p,q,b⟩
    obtain ⟨R,hr,r,g⟩ := toInto b
    refine ⟨R,hr,r,?_⟩
    intro w hw e
    obtain ⟨z,hz,t⟩ := g _ ((q.2 _ hw).mpr e)
    exact ⟨z,p.1 _ hz,(p.2 _ (p.1 _ hz)).mp hz,t⟩

theorem embeddingData (h : Relative.Embedding N (kind m) X D Y H E) :
    Induced N X D Y H E ∧ (m ≠ .ordinary → SameDegree N X D Y H E) ∧
      (m = .forest → Isometric N X D Y H E) := by
  cases m with
  | ordinary => exact ⟨h,fun e => (e rfl).elim,fun e => nomatch e⟩
  | valency => exact ⟨h.1,fun _ => h,fun e => nomatch e⟩
  | forest => exact ⟨h.1.1,fun _ => h.1,fun _ => h⟩

include U B in
theorem decodeMap (hX : X ∈ N) (hd : D ∈ N) (hY : Y ∈ N) (hh : H ∈ N)
    (d : Shape X D) (t : Shape Y H) (h : Relative.Embedding N (kind m) X D Y H E) :
    MapTest m N omega X D Y H E := by
  obtain ⟨⟨f,ind⟩,val,iso⟩ := embeddingData h
  refine ⟨matchingOf f,fun _ => maps f.1,?_⟩
  intro x hx y hy xy
  refine ⟨?_,?_⟩
  · cases m with
    | ordinary => rfl
    | valency | forest =>
      exact (backIff U hX hd hY hh hx hy).mpr ((val (by intro eq; cases eq)).2 _ hx _ hy xy)
  intro z hz w hw zw
  refine ⟨ind _ hx _ hz _ hy _ hw xy zw,?_⟩
  cases m with
  | ordinary | valency => rfl
  | forest =>
    intro n hn
    obtain ⟨k,rfl⟩ := omega_cases hn
    cases k with
    | zero =>
      have bad {R a b : ZFSet.{u}} : ¬ Steps N R (von 0) a b := by
        rintro ⟨_,_,⟨i,h,_⟩,_⟩
        exact notMem_empty _ h
      exact iff_of_false bad bad
    | succ k =>
      exact (walkIff B hX d hx hz k).symm.trans
        (((iso rfl).2 _ hx _ hz _ hy _ hw _ (B.nat k) xy zw (vonFin k)).trans
          (walkIff B hY t hy hw k))

include U B in
theorem encodeMap (hX : X ∈ N) (hd : D ∈ N) (hY : Y ∈ N) (hh : H ∈ N)
    (d : Shape X D) (t : Shape Y H) (he : E ∈ N) (h : MapTest m N omega X D Y H E) :
    ∃ F ∈ N, Relative.Embedding N (kind m) X D Y H F := by
  obtain ⟨F,hf,f,r⟩ := trim U hX hY he h.1 h.2.1
  have ind : Induced N X D Y H F := ⟨f,fun _ hx _ hz _ hy _ hw xy zw =>
    ((h.2.2 _ hx _ hy ((r _ _).mp xy).2.2).2 _ hz _ hw ((r _ _).mp zw).2.2).1⟩
  have val (ne : m ≠ .ordinary) : SameDegree N X D Y H F := by
    refine ⟨ind,?_⟩
    intro x hx y hy xy
    apply (backIff U hX hd hY hh hx hy).mp
    have a := (h.2.2 _ hx _ hy ((r _ _).mp xy).2.2).1
    cases m with
    | ordinary => exact (ne rfl).elim
    | valency | forest => exact a
  refine ⟨F,hf,?_⟩
  cases m with
  | ordinary => exact ind
  | valency => exact val (by intro eq; cases eq)
  | forest =>
    refine ⟨val (by intro eq; cases eq),?_⟩
    intro x hx z hz y hy w hw n _ xy zw fin
    obtain ⟨k,rfl⟩ := asNat fin
    have p := ((h.2.2 _ hx _ hy ((r _ _).mp xy).2.2).2 _ hz _ hw ((r _ _).mp zw).2.2).2
    exact (walkIff B hX d hx hz k).trans
      ((p _ (von_mem (k+1))).trans (walkIff B hY t hy hw k).symm)

end IU1712.Join
end
