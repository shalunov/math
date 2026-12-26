import IU822Continue
import IU822Reply

namespace IU822Internal
open FirstOrder FirstOrder.Language Oracle StrategyCoding DiagProb CodeChoice JoinProof OpenRead
universe u
variable {M : Type u} [L.Structure M]

def safeAt (z r i : M) : Prop :=
  blockLegal z i ∧ ∀ q n d, blockAt z i q n d → prefixOf r q n

def through (z b r i : M) : Prop :=
  (∀ j, mem j i → safeAt z r j) ∧ (owns b i → safeAt z r i)

def openingFits (s b r : M) : Prop :=
  ∀ z i, baire z → zero i → zero b → followsI z s → safeAt z r i

def onSide (z s b : M) : Prop :=
  (zero b → followsI z s) ∧ (¬zero b → followsII z s)

def againstSide (z t b : M) : Prop :=
  (¬zero b → followsI z t) ∧ (zero b → followsII z t)

end IU822Internal


namespace IU822Internal.Code
universe u
variable {α : Type} {M : Type u} [L.Structure M]
open Oracle StrategyCoding DiagProb CodeChoice JoinProof OpenRead

theorem dsafeAt (z r i : α) :
    Expressible (M := M) (fun valuation => safeAt (valuation z) (valuation r) (valuation i)) :=
  dand (dblockLegal z i) (dall (dall (dall (dimp (dblockAt (.inl (.inl (.inl z))) (.inl (.inl (.inl i))) (.inl (.inl (.inr ()))) (.inl (.inr ())) (.inr ())) (dprefixOf (.inl (.inl (.inl r))) (.inl (.inl (.inr ()))) (.inl (.inr ())))))))

theorem dthrough (z b r i : α) :
    Expressible (M := M) (fun valuation => through (valuation z) (valuation b) (valuation r) (valuation i)) :=
  dand (dall (dimp (dmem (.inr ()) (.inl i)) (dsafeAt (.inl z) (.inl r) (.inr ())))) (dimp (downs b i) (dsafeAt z r i))

theorem dopeningFits (s b r : α) :
    Expressible (M := M) (fun valuation => openingFits (valuation s) (valuation b) (valuation r)) :=
  dall (dall (dimp (dbaire (.inl (.inr ()))) (dimp (dzero (.inr ())) (dimp (dzero (.inl (.inl b))) (dimp (dfollowsI (.inl (.inr ())) (.inl (.inl s))) (dsafeAt (.inl (.inr ())) (.inl (.inl r)) (.inr ())))))))

theorem donSide (z s b : α) :
    Expressible (M := M) (fun valuation => onSide (valuation z) (valuation s) (valuation b)) :=
  dand (dimp (dzero b) (dfollowsI z s)) (dimp (dnot (dzero b)) (dfollowsII z s))

theorem dagainstSide (z t b : α) :
    Expressible (M := M) (fun valuation => againstSide (valuation z) (valuation t) (valuation b)) :=
  dand (dimp (dnot (dzero b)) (dfollowsI z t)) (dimp (dzero b) (dfollowsII z t))

end IU822Internal.Code

namespace IU822Internal
open FirstOrder FirstOrder.Language Oracle StrategyCoding DiagProb Code CodeChoice JoinProof OpenRead
universe u
variable {M : Type u} [L.Structure M]

theorem disjointTurns (h : M ⊨ zf) {k l e i : M}
    (he : add k k e) (hi : add l l i) (hei : succ e i) : False := by
  have eq := (position_unique h hi.nat.2.2).unique (y₁ := k) (y₂ := l)
    ⟨e,he,.inr hei⟩ ⟨i,hi,.inl rfl⟩
  subst l
  have ee := zf_add_unique h he hi
  subst e
  exact zf_no_mem_self h i hei.self

theorem owns.alternate (h : M ⊨ zf) {b i j : M}
    (ho : owns b i) (hij : succ i j) : ¬owns b j := by
  obtain ⟨k,e,he,⟨hb,rfl⟩|⟨hb,hei⟩⟩ := ho
  · rintro ⟨l,f,hf,⟨_,rfl⟩|⟨hn,_⟩⟩
    · exact disjointTurns h he hf hij
    · exact hn hb
  · rintro ⟨l,f,hf,⟨hz,_⟩|⟨_,hfj⟩⟩
    · exact hb hz
    · have efi := succ_injective h hfj hij
      subst f
      exact disjointTurns h he hf hei

theorem safeAt.mk (h : M ⊨ zf) {z r i p n b : M} (hz : baire z)
    (hl : blockLegal z i) (hp : blockAt z i p n b) (hr : prefixOf r p n) :
    safeAt z r i := by
  refine ⟨hl,fun q m d hq => ?_⟩
  obtain ⟨rfl,rfl,_⟩ := hp.unique h hz hq
  exact hr

theorem baire.sameAt {z y i a : M} (hz : baire z) (hy : baire y)
    (hza : app z i a) (hya : app y i a) : ∀ v, app z i v ↔ app y i v := by
  obtain ⟨_,_,gz⟩ := hz
  obtain ⟨_,_,gy⟩ := hy
  exact fun _ => ⟨fun hv => app_unique gz hza hv ▸ hya,
    fun hv => app_unique gy hya hv ▸ hza⟩

theorem through.past (h : M ⊨ zf) {s b z r p i : M}
    (hf : onSide z s b) (hi : nat i) (ht : through z b r i) (hp : prefixOf z p i) :
    obeys s b p i ∧ priorLegal p i ∧
    ∀ j q n d, mem j i → blockAt p j q n d → prefixOf r q n := by
  have ha : agrees z p i := agrees_symm hp.2
  refine ⟨?_,priorLegal.transfer h (fun j hj => (ht.1 j hj).1) hi ha,?_⟩
  · intro j hj ho
    obtain ⟨q,a,hq,hsa,hza⟩ := Continue.on_turn h hf.1 hf.2 ho
    exact ⟨q,a,⟨hq.1,agrees_trans hq.2
      (agrees_shorten ha (fun k hk => hi.transitive h j k hj hk))⟩,hsa,(ha j hj a).mp hza⟩
  · intro j q n d hj hq
    exact (ht.1 j hj).2 q n d (hq.transfer (fun v => (hp.2 j hj v).mp))

end IU822Internal
