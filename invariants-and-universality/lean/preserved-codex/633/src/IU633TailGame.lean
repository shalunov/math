import IU633Replies
open IU16410 IU823FO IU823FO.Machine IU633FO.PerfectGame Classical
noncomputable section
namespace IU633FO.TailGame
universe u
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {B : M.obj} {s p q : Fn M} {x y : Real M}
set_option maxHeartbeats 3000000
set_option maxRecDepth 3500

def Align (p q : Fn M) (x y : Real M) :=
  ∀ n i, (lo (p n) ≤ i → i < lo (q n) → agrees (q n) x y i) ∧
    (lo (q n) ≤ i → i < lo (p (S n)) → agrees (p (S n)) x y i)
def winsOn (B : M.obj) (p q : Fn M) := ∃ x y : Real M,
  M.mem (M.ordered (cls x) (cls y)) B ∧ Align p q x y

theorem alignedDef {a b : Γ → Fn M} {r t : Γ → Real M}
    (u : FnV C a) (v : FnV C b) (h : RV C r) (k : RV C t) :
    D C (fun z => Align (a z) (b z) (r z) (t z)) := by
  unfold Align agrees leftBits rightBits
  obtain ⟨_,_,rfl⟩ := u.repr
  obtain ⟨_,_,rfl⟩ := v.repr
  have f := h.bit
  have g := k.bit
  obtain ⟨_,l,eq⟩ := f.repr
  obtain ⟨_,m,ex⟩ := g.repr
  simp only [funext_iff] at eq ex
  simp only [eq,ex]
  fw

theorem value (ad : AD M) (B : M.obj) :
    Win (winsOn (M:=M) B) True ∨ Win (winsOn (M:=M) B) False := by
  apply determined ad
  intro Δ A a b u v
  unfold winsOn; apply D.exR; apply D.exR
  have l := RV.view (V.last A).up
  have r := RV.view (V.last A.up)
  exact (((clsDef l).ord (clsDef r)).mem (V.const _)).and
    (alignedDef u.up.up v.up.up l r)

theorem forcedTail {r t : Real M} (iq : Inside q) (a : Align p q r t)
    (e : ∀ n, n ≤ lo (q n) ∧ (∀ i, i < lo (q n) → agrees (q n) x y i) ∧
      ∀ i, lo (q n) ≤ i → i < lo (p (S n)) → agrees (p (S n)) x y i) :
    cls r = cls x ∧ cls t = cls y := by
  have h (i) (l : lo (p 0) ≤ i) : bit r i = bit x i ∧ bit t i = bit y i := by
    obtain ⟨n,b,prev⟩ := least (P:=fun n => i < lo (q n))
      ((Num.const i).lt ((FnV.fixed iq).call (Num.norm (V.root M))).lo)
      ⟨S i,tll (next i) (e _).1⟩
    have k {w} (u : agrees w r t i) (v : agrees w x y i) :
        bit r i = bit x i ∧ bit t i = bit y i :=
      ⟨u.1.trans v.1.symm,u.2.trans v.2.symm⟩
    rcases total (lo (p n)) i with u|u
    · exact k ((a n i).1 u b) ((e n).2.1 i b)
    rcases casesN n with rfl|⟨j,rfl⟩
    · exact (nlt l u).elim
    have t' := (total _ _).resolve_right (prev j (next j))
    exact k ((a j i).2 t' u) ((e j).2.2 i t' u)
  exact ⟨(cls_eq _ _).mpr ⟨_,fun i l => (h i l).1⟩,(cls_eq _ _).mpr ⟨_,fun i l => (h i l).2⟩⟩

def play (s : Fn M) (x y : Real M) (n h : N M) := pick 0 (Smallest (canPlay s x y n h))
theorem playStep (hs : Inside s) (x y : Real M) : Step (play s x y) := by
  intro Δ A i j d e
  unfold play; apply Num.pick
  unfold Smallest canPlay agrees leftBits rightBits answer bit
  obtain ⟨_,rfl⟩ := hs.repr
  fw

theorem validPlay (hs : Inside s) (h : ∀ n j, ∃ w, canPlay s x y n j w) (n j : N M) :
    canPlay s x y n j (play s x y n j) := by
  obtain ⟨_,v⟩ := least (P:=canPlay s x y n j) (by
    unfold canPlay agrees leftBits rightBits answer bit
    obtain ⟨_,rfl⟩ := hs.repr
    fw) (h n j)
  unfold play; rw [pick_spec v (fun _ a => a.eq v)]; exact v.1

def after (s : Fn M) (z : N M) :=
  s (cp (S (lo (lo z))) (cp (hi (lo z)) (cp (s (lo z)) (hi z))))
theorem afterIn (hs : Inside s) : Inside (after s) := by
  obtain ⟨_,rfl⟩ := hs.repr
  apply graph_exists; unfold after; fw
theorem afterEq (s : Fn M) (n h w : N M) :
    answer (after s) n h w = s (cp (S n) (cp h (cp (s (cp n h)) w))) := by
  simp only [answer,after,lo_cp,hi_cp]

theorem decidePairs (ad : AD M) (B : M.obj) :
    ∃ (b : Prop) (G : M.obj), DensePairs M G ∧
      ∀ x y : Real M, PassPair G x y → (M.mem (M.ordered (cls x) (cls y)) B ↔ b) := by
  rcases value ad B with ⟨s,hs,f⟩|⟨s,hs,f⟩
  · obtain ⟨G,d,z⟩ := denseReplies (afterIn hs)
    refine ⟨True,G,d,fun x y t => iff_true_intro ?_⟩
    have a : Step (fun n h => s (cp n h)) := fun i j => (FnV.fixed hs).call (i.cp j)
    obtain ⟨p,q,ip,iq,u⟩ := run (a:=fun n h => s (cp n h)) (b:=play (after s) x y)
      a (playStep (afterIn hs) x y)
    obtain ⟨r,t',w,l⟩ := (f p q ip iq (fun n => by rw [ite_true]; exact (u n).1)).mpr trivial
    have e (n) : canPlay (after s) x y n (history p q n) (q n) := by
      rw [(u n).2]; exact validPlay (afterIn hs) (z x y t) _ _
    have j (n) : p (S n) = answer (after s) n (history p q n) (q n) := by
      rw [afterEq,(u (S n)).1,hist_s ip iq,(u n).1]
    obtain ⟨r1,r2⟩ := forcedTail (x:=x) (y:=y) iq l
      (fun n => by rw [j n]; exact e n)
    rw [← r1,← r2]; exact w
  · obtain ⟨G,d,z⟩ := denseReplies hs
    refine ⟨False,G,d,fun x y t => iff_false_intro ?_⟩
    intro w
    let a := play s x y
    let b := fun n h => answer s n h (a n h)
    have da : Step a := playStep hs x y
    have db : Step b := fun i j => (FnV.fixed hs).call ((i.cp j).cp (da i j))
    obtain ⟨p,q,ip,iq,u⟩ := run (a:=a) (b:=b) da db
    have v (n) : q n = answer s n (history p q n) (p n) := by
      rw [(u n).1,(u n).2]
    have e (n) : n ≤ lo (p n) ∧ (∀ i, i < lo (p n) → agrees (p n) x y i) ∧
        ∀ i, lo (p n) ≤ i → i < lo (q n) → agrees (q n) x y i := by
      rw [v n,(u n).1]; exact validPlay hs (z x y t) _ _
    exact (f p q ip iq (fun n => by rw [ite_false]; exact v n)).mp
      ⟨x,y,w,fun n i => ⟨(e n).2.2 i,fun _ => (e (S n)).2.1 i⟩⟩

theorem squareAD (ad : AD M) (Q : M.obj) : Square M Q := by
  intro B _
  obtain ⟨b,G,d,r⟩ := decidePairs ad B
  obtain ⟨F,hF,v⟩ := turn d
  have h {H} (t : DensePairs M H) {P : M.obj → M.obj → Prop}
      (w : ∀ x y : Real M, PassPair H x y → P (cls x) (cls y)) :
      Large M (fun a => Large M (P a)) := by
    obtain ⟨D,dD,l⟩ := sections t
    refine ⟨_,dD,fun x hx => ?_⟩
    obtain ⟨J,dJ,e⟩ := l _ hx
    exact ⟨_,dJ,fun y hy => w x y (e y hy)⟩
  exact ⟨b,h d r,h hF (fun x y p => r _ _ (v x y p))⟩
end IU633FO.TailGame
