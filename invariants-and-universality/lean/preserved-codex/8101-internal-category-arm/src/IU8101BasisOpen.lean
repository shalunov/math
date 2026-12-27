import IU8101Basis

open IU16410 IU823FO IU8111 Classical
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

namespace ProductSpace
variable {B : ProductSpace M} {x y z : M.obj} {a b c n m : N M} {P Q : M.obj → Prop}

theorem Valid.near_open (p : B.Valid) (hx : M.mem x B.Y) (n : N M) :
    B.Open (B.Near n x) := by
  obtain ⟨_,q⟩ := p.2
  intro y hy h
  let L := fun j : N M => ∃ m : N M, ∀ z, M.mem z B.Y → B.Near m y z →
    ∀ i : N M, M.mem i.v B.I → i < j → i < n →
      Close M (read M B.Dm i.v) n (read M x i.v) (read M z i.v)
  have e (j) : L j := by
    apply D.ind (r:=L) _ _ _ j
    · unfold L Near Close Sets.atPair
      fd
    · exact ⟨0,fun _ _ _ i _ l => (lt0 i l).elim⟩
    intro i ih
    obtain ⟨m,t⟩ := ih
    by_cases v : M.mem i.v B.I ∧ i < n
    · have d := (q.atCoord i).dist
      obtain ⟨k,r⟩ := ball_open d (coord hy v.1) (coord hx v.1)
        (d.flip (coord hx v.1) (coord hy v.1) (h i v.1 v.2))
      let g := plus m (plus (S i) k)
      refine ⟨g,fun z hz w j hj l s => ?_⟩
      rcases ltS.mp l with rfl|l
      · have a : j < g := Sle.mp (ll (leP _ _) (leQ _ _))
        exact d.flip (coord hz hj) (coord hx hj)
          (r _ (coord hz hj) (d.antitone (coord hy hj) (coord hz hj)
            (ll (leQ _ _) (leQ _ _)) (w j hj a)))
      exact t _ hz (p.mono hy hz (leP _ _) w) j hj l s
    refine ⟨m,fun z hz w j hj l s => ?_⟩
    rcases ltS.mp l with rfl|l
    · exact (v ⟨hj,s⟩).elim
    exact t _ hz w j hj l s
  obtain ⟨m,t⟩ := e n
  exact ⟨m,fun z hz w i hi l => t z hz w i hi l l⟩

theorem Valid.ball_open (p : B.Valid) (b : N M) : B.Open (B.Ball b) :=
  p.near_open (p.point b) _

theorem Open.inter (u : B.Open P) (v : B.Open Q) (p : B.Valid) :
    B.Open (fun x => P x ∧ Q x) := by
  rintro x hx ⟨a,b⟩
  obtain ⟨i,h⟩ := u x hx a
  obtain ⟨j,k⟩ := v x hx b
  exact ⟨plus i j,fun y hy t =>
    ⟨h y hy (p.mono hx hy (leP _ _) t),k y hy (p.mono hx hy (leQ _ _) t)⟩⟩

theorem Open.basis (u : B.Open P) (p : B.Valid) (hx : M.mem x B.Y) (v : P x) :
    ∃ b : N M, B.Ball b x ∧ ∀ y, M.mem y B.Y → B.Ball b y → P y := by
  obtain ⟨n,w⟩ := u x hx v
  obtain ⟨b,_,t,k⟩ := p.shrink hx n
  exact ⟨b,t,fun y hy l => w y hy (k y hy (p.mono (p.point b) hy (.inr (next _)) l))⟩

theorem Valid.common (p : B.Valid) (hx : M.mem x B.Y) (u : B.Ball a x) (v : B.Ball b x) :
    ∃ c : N M, B.Ball c x ∧ B.Ref c a ∧ B.Ref c b := by
  obtain ⟨c,l,k⟩ := ((p.ball_open a).inter (p.ball_open b) p).basis p hx ⟨u,v⟩
  exact ⟨c,l,fun y hy w => (k y hy w).1,fun y hy w => (k y hy w).2⟩

theorem ref_self (B : ProductSpace M) (b : N M) : B.Ref b b := fun _ _ h => h
theorem Ref.trans (h : B.Ref c b) (l : B.Ref b a) : B.Ref c a :=
  fun _ hx w => l _ hx (h _ hx w)

theorem Open.equiv (B : ProductSpace M) (P : M.obj → Prop) :
    B.Open P ↔ B.chart.IsOpen (fun x => P x.val) :=
  ⟨fun e x u => let ⟨n,h⟩ := e x.val x.property u; ⟨n,fun y => h _ y.property⟩,
   fun e x hx u => let ⟨n,h⟩ := e ⟨x,hx⟩ u; ⟨n,fun y hy => h ⟨y,hy⟩⟩⟩

theorem Open.test (o : B.Open P) (d : D (base M) P) : Test B.chart P :=
  test_open d ((Open.equiv B P).mp o)

theorem Valid.numbered (p : B.Valid) :
    ∃ G, On M M.omega G ∧ ∀ b : N M,
      (∀ x, M.mem x (read M G b.v) ↔ M.mem x B.Y ∧ B.Ball b x) ∧
      M.mem (B.center b) (read M G b.v) ∧ B.chart.IsOpen (B.chart.test (read M G b.v)) := by
  let F := fun k => cut B.chart (B.Ball (asN M k))
  have v : V (base M) F := cutV B.chart (T:=fun k => B.Ball (asN M k))
    (B.ballD (Num.norm (V.root M)).up.up (V.last _))
  obtain ⟨w,e⟩ := tab_spec M.omega v
  refine ⟨_,w,fun b => ?_⟩
  rw [e _ b.ok]
  unfold F
  rw [asN_v]
  have u (x) : M.mem x (cut B.chart (B.Ball b)) ↔ M.mem x B.Y ∧ B.Ball b x :=
    Chart.part_spec (B.ballD (Num.const b) (V.root M)) x
  refine ⟨u,(u _).mpr ⟨p.point b,p.basic b⟩,?_⟩
  apply (Open.equiv B (fun x => M.mem x (cut B.chart (B.Ball b)))).mp
  intro x hx l
  obtain ⟨n,k⟩ := p.ball_open b x hx ((u x).mp l).2
  exact ⟨n,fun y hy t => (u y).mpr ⟨hy,k y hy t⟩⟩
end ProductSpace
end IU8101.FO
