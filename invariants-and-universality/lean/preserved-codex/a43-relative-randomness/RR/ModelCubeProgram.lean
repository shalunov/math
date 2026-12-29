import RR.ModelCubeToken
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Cubical
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500

variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {m n x y z w a b c h d l r s t p q : N M} {P Q : N M → Prop}
variable {F G : N M → N M → Prop} {f g : Fn M}


open Rounding
variable {u₀ v₀ k₀ i₀ : N M}

variable {o : Op M} {e : N M}

def Accepted (o : Op M) (n x e y : N M) :=
  y = cp (lo y) (hi y) ∧ o.live (cp e (hi y)) ∧
    let w := o.need (cp e (hi y))
    ∀ i, i < lo w → ∃ p, Token x n (look w i) (lo y) p

def first (o : Op M) (n x e : N M) := minim (Accepted o n x e)
def reply (o : Op M) (n x e : N M) := hi (first o n x e)

theorem acceptedD {u : Γ → N M} (o : Op M) (a : Num A i) (b : Num A j)
    (c : Num A k) (d : Num A u) : D A (fun z => Accepted o (i z) (j z) (k z) (u z)) := by
  apply D.and (d.eq (d.lo.cp d.hi))
  apply D.and (o.test.localPred (c.cp d.hi))
  have w := (FnV.fixed o.asks.1).call (c.cp d.hi)
  have r := Num.norm (V.last A)
  apply D.allN
  apply D.imp (r.lt w.lo.up)
  apply D.exN
  exact tokenD b.up.up a.up.up (w.up.look r).up d.lo.up.up (Num.norm (V.last A.up))

theorem replyD (o : Op M) (a : Num A i) (b : Num A j) (c : Num A k) :
    Num A (fun z => reply o (i z) (j z) (k z)) :=
  (minD (P:=fun z => Accepted o (i z) (j z) (k z))
    (acceptedD o a.up b.up c.up (Num.norm (V.last _)))).hi

theorem accept_sound (v : Brackets g) (h : block f g n z l) (b : t < places n)
    (u : Accepted o n (look z t) e y) (s : y ≤ l) :
    Fires o (record g) e (hi y) := by
  refine ⟨u.2.1,fun i r => ?_⟩
  obtain ⟨_,q⟩ := u.2.2 i r
  exact token_sound v h b q (ll (lo_le _) s)

def Decoded (o : Op M) (g : Fn M) (e y : N M) :=
  y = cp (lo y) (hi y) ∧ o.live (cp e (hi y)) ∧
    let w := o.need (cp e (hi y))
    ∀ i, i < lo w → ∃ p, needDepth (look w i) p ≤ lo y ∧
      debt g (look w i) p < credit g (look w i) p

theorem decodedD (v : Inside g) (o : Op M) : SeqDef M (Decoded o g) := by
  intro Γ A i j c d
  apply D.and (d.eq (d.lo.cp d.hi))
  apply D.and (o.test.localPred (c.cp d.hi))
  have w := (FnV.fixed o.asks.1).call (c.cp d.hi)
  have r := Num.norm (V.last A)
  apply D.allN
  apply D.imp (r.lt w.lo.up)
  apply D.exN
  have x := (w.up.look r).up
  have y := Num.norm (V.last A.up)
  exact ((needDepthD x y).le d.lo.up.up).and (costD v x y)

theorem decoded (v : Inside g) (u : Hits o (record g) e) : ∃ y, Decoded o g e y := by
  obtain ⟨a,c,d⟩ := u
  let w := o.need (cp e a)
  let P := fun i p => debt g (look w i) p < credit g (look w i) p
  have q : SeqDef M P := fun i p => costD v ((Num.const _).look i) p
  obtain ⟨s,h⟩ := finite_witness q (lo w) (fun i t => (recorded v _).mp (d i t))
  have r := Num.norm (V.root M)
  have y : Inside (fun i => needDepth (look w i) (look s i)) :=
    graph_exists (needDepthD ((Num.const _).look r) ((Num.const _).look r))
  obtain ⟨m,j⟩ := finite_bound y (lo w)
  refine ⟨cp m a,?_⟩
  simp only [Decoded,lo_cp,hi_cp]
  exact ⟨trivial,c,fun i t => ⟨_,j i t,h i t⟩⟩

theorem accept_complete (h : block f g n z l) (b : t < places n)
    (u : Decoded o g e y) (s : y ≤ l) : Accepted o n (look z t) e y := by
  refine ⟨u.1,u.2.1,fun i r => ?_⟩
  obtain ⟨p,a,c⟩ := u.2.2 i r
  exact ⟨p,token_complete h b c a (ll (lo_le _) s)⟩

theorem reply_correct (v : Brackets g) (h : block f g n z l) (b : t < places n)
    (u : Decoded o g e y) (s : y ≤ l) :
    reply o n (look z t) e ≤ y ∧ Fires o (record g) e (reply o n (look z t) e) := by
  have r := accept_complete h b u s
  have a := min_spec (P:=Accepted o n (look z t) e)
    (fun d => acceptedD o (Num.const _) (Num.const _) (Num.const _) d) ⟨y,r⟩
  have q : first o n (look z t) e ≤ y :=
    (total _ _).resolve_right (fun j => a.2 _ j r)
  have j : reply o n (look z t) e ≤ first o n (look z t) e :=
    ll (cpR _ _) (.inl a.1.1.symm)
  exact ⟨ll j q,accept_sound v h b a.1 (ll q s)⟩

end RR.Internal.Cubical
