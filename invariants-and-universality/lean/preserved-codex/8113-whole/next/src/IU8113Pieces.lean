import IU8113Rate

open IU16410 IU823FO IU821FO IU8111 Classical
noncomputable section
namespace IU8113
universe u
variable {M : Model.{u}} {F I : M.obj}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000


variable {f d m : Fn M} {W U b : Real M} {G : M.obj}
def layerOf (m : Fn M) (j : N M) := m (cp (lo j) 0)
def gapBits (m : Fn M) (j : N M) := S (m (cp (lo j) (S (hi j))))

def seekStage (m f d : Fn M) (j n : N M) :=
  stretch (pred (d (cp (layerOf m j) (S (gapBits m j))))) n ≤
    stretch (ones (f (cp (layerOf m j) n))) (S (gapBits m j))

def firstStage (m f d : Fn M) (j : N M) := minim (seekStage m f d j)
def atStage (m f d : Fn M) (j : N M) := plus (hi j) (firstStage m f d j)

theorem seek_pc (u : Computes (bit b) m) (v : Computes (bit b) f)
    (z : Computes (bit b) d) :
    ∃ r : Fn M, Computes (bit b) r ∧ ∀ j n, r (cp j n) = 0 ↔ seekStage m f d j n := by
  let i := Computes.ident (o:=bit b)
  have l := u.ap (i.left.left.pair (Computes.kon 0))
  have k := (u.ap (i.left.left.pair i.left.right.succ)).succ.succ
  have x := (z.ap (l.pair k)).prev
  have y := (onesPC (bit b)).ap (v.ap (l.pair i.right))
  refine ⟨_,(shiftPC x i.right).cut (shiftPC y k),fun j n => ?_⟩
  simp only [cut_le,lo_cp,hi_cp,seekStage,layerOf,gapBits]

theorem seek_reaches (m d : Fn M) (j n : N M)
    (t : ∀ r, ExactMask (f (cp (layerOf m j) r)) r (stage W 0 r)) :
    seekStage m f d j n ↔ Reaches W 0 (S (gapBits m j))
      (pred (d (cp (layerOf m j) (S (gapBits m j))))) n := by
  unfold seekStage Reaches
  rw [population (t n)]

theorem timing (u : Computes (bit b) m) (v : Computes (bit b) f)
    (z : Computes (bit b) d) (h : Layers M G f d) :
    Computes (bit b) (atStage m f d) ∧ ∀ j, seekStage m f d j (firstStage m f d j) := by
  obtain ⟨r,e,y⟩ := seek_pc u v z
  have t (j) : Machine.Smallest (seekStage m f d j) (firstStage m f d j) := by
    apply min_spec
    · intro Γ A i a
      exact (((FnV.fixed e.1).call ((Num.const j).cp a)).eq (Num.const _)).congr (fun _ => y _ _)
    obtain ⟨W,g,_,_,p⟩ := h (layerOf m j)
    obtain ⟨n,o⟩ := rounded_reaches (p (S (gapBits m j))).1
    exact ⟨n,(seek_reaches m d j n g).mpr o⟩
  have q : Computes (bit b) (firstStage m f d) := e.search
    (fun j => ⟨(y _ _).mpr (t j).1,fun i l g => (t j).2 i l ((y _ _).mp g)⟩)
  exact ⟨Computes.ident.right.add q,fun j => (t j).1⟩

def chunk (m f u : Fn M) (j : N M) :=
  if hi j = 0 then f (cp (layerOf m j) (u j))
  else clip (cp (u j) (cp (f (cp (layerOf m j) (u j)))
    (f (cp (layerOf m j) (u (cp (lo j) (pred (hi j))))))))

theorem chunkPC {u : Fn M} (v : Computes (bit b) m)
    (p : Computes (bit b) f) (t : Computes (bit b) u)
    (c : Computes (bit b) clip) : Computes (bit b) (chunk m f u) := by
  let i := Computes.ident (o:=bit b)
  have j := v.ap (i.left.pair (Computes.kon 0))
  have a := p.ap (j.pair t)
  have e := p.ap (j.pair (t.ap (i.left.pair i.right.prev)))
  exact i.right.ifz a (c.ap (t.pair (a.pair e)))

theorem chunk_zero (m f u : Fn M) (i : N M) :
    chunk m f u (cp i 0) = f (cp (m (cp i 0)) (u (cp i 0))) := by
  simp only [chunk,layerOf,hi_cp,lo_cp,ite_true]

theorem chunk_succ {i : N M} (m u : Fn M)
    (t : ∀ n, ExactMask (f (cp (m (cp i 0)) n)) n (stage W 0 n)) (j : N M) :
    ExactMask (chunk m f u (cp i (S j))) (u (cp i (S j)))
      (Tail W 0 (u (cp i j)) (u (cp i (S j)))) := by
  let a := fun n => f (cp (m (cp i 0)) n)
  let w := cp (u (cp i (S j))) (cp (a (u (cp i (S j)))) (a (u (cp i j))))
  have e : Diff w = Tail W 0 (u (cp i j)) (u (cp i (S j))) := by
    funext x; apply propext
    simp only [Diff,w,lo_cp,hi_cp,Tail,a,(t _).bans (stageL _ _ _) x]
  have r := clip_spec w
  rw [e,show lo w = u (cp i (S j)) from lo_cp _ _] at r
  simp only [chunk,hi_cp,lo_cp,layerOf,ite_eq_right (sn _),pred_s]
  exact r

theorem chunk_tail {i : N M} (j : N M)
    (t : ∀ r, ExactMask (f (cp (m (cp i 0)) r)) r (stage W 0 r))
    (u : ∀ k, FloorAt W k (d (cp (m (cp i 0)) k)) ∧ Cap W k (S (d (cp (m (cp i 0)) k))))
    (r : ∀ j, seekStage m f d j (firstStage m f d j)) :
    let g := atStage m f d
    let n := g (cp i (S j))
    let P := Tail W 0 (g (cp i j)) n
    Local n P ∧ stretch (size P n) (S (m (cp i (S j)))) ≤ pow n := by
  have y : layerOf m (cp i j) = m (cp i 0) := by rw [layerOf,lo_cp]
  have q := (seek_reaches (f:=f) (W:=W) m d (cp i j) _ (by rw [y]; exact t)).mp (r _)
  rw [y] at q
  have l : gapBits m (cp i j) = S (m (cp i (S j))) := by rw [gapBits,lo_cp,hi_cp]
  rw [l] at q
  exact rounded_tail (reaches_later q (leQ _ _)) (u _).2

theorem legal_cap {n w : N M} (p : Legal w n) : Cap (finiteOpen w) n 1 := by
  intro a
  have g := (legal_iff _ _).mp p a
  have e : charge (finiteOpen w) 0 a = charge (finiteOpen w) n a := by
    unfold charge; apply congrArg count; funext t; simp only [Hit,finiteOpen_mark]
  rw [e]; exact g

theorem chunks (vm : Computes (bit b) m) (vc : Computes (bit b) clip)
    {x : Real M} (h : ¬SchnorrRandom b x) :
    ∃ z : Fn M, Computes (bit b) z ∧
      (∀ j, Cap (finiteOpen (z j)) (S (m j)) 1) ∧
      ∀ i, ∃ j, lo j = i ∧ OpenAt (finiteOpen (z j)) 0 x := by
  obtain ⟨G,u⟩ := not_forall.mp h
  have t : SchnorrTest b G := byContradiction fun k => u fun p => (k p).elim
  have a (i) : OpenAt (entry M G i) 0 x := not_not.mp fun g => u fun _ => ⟨i,g⟩
  obtain ⟨f,d,v,w,y⟩ := layers_of_test t
  obtain ⟨p,r⟩ := timing vm v w y
  let g := atStage m f d
  refine ⟨_,chunkPC vm v p vc,?_,?_⟩
  · intro j
    obtain ⟨i,l,e⟩ := IU882.cp_onto j
    subst j
    obtain ⟨W,q,_,c,o⟩ := y (m (cp i 0))
    rcases casesN l with rfl|⟨j,rfl⟩
    · rw [chunk_zero]; exact initial_cap c (q _)
    obtain ⟨l,s⟩ := chunk_tail j q o r
    exact legal_cap ((chunk_succ m g q j).legal (tailR _ _ _ _) l s)
  intro i
  obtain ⟨W,q,e,_,o⟩ := y (m (cp i 0))
  obtain ⟨n,bn⟩ := (covered W x 0).mp ((e _).mpr (a _))
  have d' := (FnV.fixed (A:=base M) p.1).call ((Num.const i).cp (Num.norm (V.root M)))
  have le : n ≤ g (cp i n) := by unfold g atStage; rw [hi_cp]; exact leP _ _
  obtain ⟨j,bj,first⟩ := Machine.least (P:=fun j => stage W 0 (g (cp i j)) x)
    (stageD (RV.const _) (Num.const _) d' (RV.const _)) ⟨n,stage_mono le x bn⟩
  refine ⟨cp i j,lo_cp _ _,(finiteOpen_eq _ _ _).mpr ?_⟩
  rcases casesN j with rfl|⟨j,rfl⟩
  · rw [chunk_zero]; exact ((q _).bans (stageL _ _ _) _).mpr bj
  exact ((chunk_succ m g q j).bans (chunk_tail j q o r).1 _).mpr ⟨bj,first j (next j)⟩

end IU8113
