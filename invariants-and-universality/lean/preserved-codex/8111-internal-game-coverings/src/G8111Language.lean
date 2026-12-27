import G8111Laws

/-! Pure-membership tests for the graph conditions, including strategy coherence and play lifting. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2300000
set_option maxRecDepth 4800
variable {Γ : Type u} {C : Ctx M Γ}
variable {a b c d : Γ → M.obj} {i j : Γ → N M}
variable {A B X Y Z f g h p s x y : M.obj} {n m k : N M}
variable {T U R : Tree M} {r : Prop} {q t : M.obj}


def IsProjection (T U : Tree M) (G : M.obj) :=
  Maps M T.nodes U.nodes G ∧
  (∀ f, M.mem f T.nodes → depth U (read M G f) = depth T f) ∧
  ∀ f, M.mem f T.nodes → ∀ n, n ≤ depth T f →
    cut (read M G f) n = read M G (cut f n)

theorem projectionD (T U : Tree M) (v : V C a) :
    D C (fun z => Projection T U (a z)) := by
  have d : D C (fun z => IsProjection T U (a z)) := by
    let f := V.last C
    let e := depthD T f
    let g := v.up.rd f
    let h := f.mem (V.const T.nodes)
    let n := Num.norm (V.last C.up)
    apply D.and (mapsD (V.const _) (V.const _) v)
    apply D.and
    · apply D.all
      exact h.imp ((depthD U g).eq e)
    apply D.all
    apply D.imp h
    apply D.allN
    exact (n.le e.up).imp ((cutD g.up n).eq (v.up.up.rd (cutD f.up n)))
  exact d.congr fun _ => ⟨fun ⟨x,y,z⟩ => ⟨x,y,z⟩,fun h => ⟨h.maps,h.length,h.initial⟩⟩

theorem sendD (u : V C a) (l : Num C i) (s : V C b) :
    V C (fun z => send (a z) (i z) (b z)) := (u.rd l.v).rd s

def IsLevels (T U : Tree M) (r : Prop) (G : M.obj) :=
  Exact M M.omega (read M G) G ∧
  (∀ n : N M, Maps M (stock T r n.v) (stock U r n.v) (read M G n.v)) ∧
  ∀ (n : N M) s, Legal T r n.v s → ∀ m, m ≤ n →
    trim U r (send G n s) m = send G m (trim T r s m)

theorem levelsD (T U : Tree M) (r : Prop) (v : V C a) :
    D C (fun z => Levels T U r (a z)) := by
  have d : D C (fun z => IsLevels T U r (a z)) := by
    let n := Num.norm (V.last C)
    let s := V.last C.up
    let m := Num.norm (V.last C.up.up)
    apply D.and
    · unfold Exact; fo
    apply D.and
    · apply D.allN
      exact mapsD (stockD T r n.v) (stockD U r n.v) (v.up.rd n.v)
    apply D.allN; apply D.all
    apply D.imp (legalD T r n.v.up s)
    apply D.allN
    exact (m.le n.up.up).imp ((trimD U r (sendD v.up.up.up n.up.up s.up) m).eq
      (sendD v.up.up.up m (trimD T r s.up m)))
  exact d.congr fun _ => ⟨fun ⟨x,y,z⟩ => ⟨x,y,z⟩,fun h => ⟨h.sequence,h.maps,h.coherent⟩⟩

theorem forwardD (T U : Tree M) (r : Prop) (u : V C a) (v : V C b) :
    V C (fun z => whole T U r (a z) (b z)) :=
  let x := V.last C
  let l := (depthD U x).s
  drawD (F:=fun z => diagonal T U r (a z) (b z)) (V.const _)
    ((sendD u.up l (trimD T r v.up l)).rd x)

theorem projectedD (u : V C a) (v : V C b) :
    V C (fun z => project M (a z) (b z)) :=
  let x := V.last C
  drawD (F:=fun z y => read M (read M (a z) (cut (b z) (S (asN M y)))) y)
    (V.const _) ((u.up.rd (cutD v.up (Num.norm x).s)).rd x)

def Lifting (T U : Tree M) (r : Prop) (G H : M.obj) :=
  ∀ s, Strategy T r s → ∀ q, Path U q → Follows M r (whole T U r H s) q →
    ∃ p, Path T p ∧ Follows M r s p ∧ project M G p = q

theorem liftingD (T U : Tree M) (r : Prop) (u : V C a) (v : V C b) :
    D C (fun z => Lifting T U r (a z) (b z)) := by
  let s := V.last C
  let q := V.last C.up
  let p := V.last C.up.up
  apply D.all
  apply D.imp (legalD T r (V.const _) s)
  apply D.all
  apply D.imp (pathD U q)
  apply D.imp (obeysD r (forwardD T U r v.up.up s.up) q (V.const _))
  apply D.ex
  exact (pathD T p).and ((obeysD r s.up.up p (V.const _)).and
    ((projectedD u.up.up.up p).eq q.up))

def ValidCode (T U : Tree M) (x : M.obj) :=
  let G := firstObj M x
  let H := firstObj M (secondObj M x)
  let K := secondObj M (secondObj M x)
  x = M.ordered G (M.ordered H K) ∧ Projection T U G ∧
    Levels T U True H ∧ Levels T U False K ∧
    Lifting T U True G H ∧ Lifting T U False G K

theorem validD (T U : Tree M) (u : V C a) :
    D C (fun z => ValidCode T U (a z)) :=
  let x := IU8111.fstD u
  let y := IU8111.fstD (IU8111.sndD u)
  let w := IU8111.sndD (IU8111.sndD u)
  (u.eq (x.ord (y.ord w))).and ((projectionD T U x).and
    ((levelsD T U True y).and ((levelsD T U False w).and
    ((liftingD T U True x y).and (liftingD T U False x w)))))

theorem valid_iff (T U : Tree M) (x : M.obj) :
    ValidCode T U x ↔ ∃ c : Cover T U, x = c.code := by
  constructor
  · intro a
    let G := firstObj M x
    let H := firstObj M (secondObj M x)
    let K := secondObj M (secondObj M x)
    obtain ⟨d,e,l,w,i,j⟩ := a
    refine ⟨⟨G,H,K,e,?_,?_⟩,d⟩
    · intro r
      by_cases b : r
      · rw [propext (iff_true_intro b),chooseSide,ite_true]; exact l
      rw [propext (iff_false_intro b),chooseSide,ite_false]; exact w
    intro r
    by_cases b : r
    · rw [propext (iff_true_intro b),chooseSide,ite_true]; exact i
    rw [propext (iff_false_intro b),chooseSide,ite_false]; exact j
  rintro ⟨c,rfl⟩
  have l := c.levels True
  have k := c.levels False
  have u := c.lift True
  have v := c.lift False
  simp only [chooseSide,ite_true,ite_false] at l k u v
  simp only [ValidCode,Cover.code,fst_pair,snd_pair]
  exact ⟨trivial,c.projection,l,k,u,v⟩

end IU8111DC.TreeGame
