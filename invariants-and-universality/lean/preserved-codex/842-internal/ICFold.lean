import ICPair

namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k l m n f g p q t r s u v : V}

def link (g i j p : V) := ∃ a, op i j a ∧ G g a p
def fold (z w g f n r : V) :=
  ∃ j t, succ n j ∧ seq w j t ∧ G t z z ∧ G t n r ∧
    ∀ i k a b c, e i n → succ i k → G t i a → G f i b → G t k c → link g a b c
def histCode (z w g f p : V) :=
  ∃ n r, N w n ∧ seq w n f ∧ fold z w g f n r ∧ link g n r p

namespace ZF
variable (h : ZF z w)
include h
theorem linkUnique (gi : inj g (box w w) (N w)) (p : link g a b x) (q : link g a b y) :
    x = y := by
  obtain ⟨i,o,ix⟩ := p
  obtain ⟨j,o',jy⟩ := q
  rw [h.opSingle o' o] at jy
  exact gi.1.unique ix jy (gi.1.typed ix).1

omit h in
theorem linkInjective (gi : inj g (box w w) (N w)) (p : link g a b x) (q : link g c d x) :
    a = c ∧ b = d := by
  obtain ⟨i,o,ix⟩ := p
  obtain ⟨j,o',jx⟩ := q
  rw [gi.2 _ _ _ jx ix] at o'
  exact opUnique o o'

omit h in
theorem linkNat (gi : inj g (box w w) (N w)) (p : link g a b x) : N w x := by
  obtain ⟨_,_,ix⟩ := p
  exact (gi.1.typed ix).2

theorem linkExists (gi : inj g (box w w) (N w)) (na : N w a) (nb : N w b) :
    ∃ r, link g a b r := by
  obtain ⟨i,o⟩ := h.opExists a b
  obtain ⟨r,ir⟩ := gi.1.val (x := i) ⟨a,b,na,nb,o⟩
  exact ⟨r,i,o,ir⟩

theorem foldZero (g f : V) : fold z w g f z z := by
  obtain ⟨j,_,sj⟩ := h.next h.zero
  obtain ⟨t,ft,pt⟩ := h.appendGraph (i := z) (f := z) (D := N w)
    (h.emptySeq z).1 sj h.zero
  have tz := (pt _ _).mpr (.inr ⟨rfl,rfl⟩)
  exact ⟨j,t,sj,ft,tz,tz,fun _ _ _ _ _ iz => (h.empty _ iz).elim⟩

theorem foldNext (gi : inj g (box w w) (N w)) (ni : N w i) (ij : succ i j)
    (ff : seq w n f) (ib : G f i b) (fi : fold z w g f i a) (l : link g a b c) :
    fold z w g f j c := by
  obtain ⟨j',t,ij',st,tz,ia,step⟩ := fi
  have eq := h.uniqueSucc ij ij'
  subst j'
  obtain ⟨k,_,jk⟩ := h.next (h.nextMem ni ij)
  obtain ⟨u,fu,pu⟩ := h.appendGraph st jk (linkNat gi l)
  have prev {m d : V} (mj : e m j) (md : G u m d) : G t m d :=
    ((pu _ _).mp md).resolve_right fun q => h.irreflexive j (q.1 ▸ mj)
  refine ⟨k,u,jk,fu,(pu _ _).mpr (.inl tz),(pu _ _).mpr (.inr ⟨rfl,rfl⟩),?_⟩
  intro m r x y v mj mr mx my rv
  rcases (ij m).mp mj with mi|rfl
  · have rj := (ij r).mpr (h.succLe ni mr mi)
    exact step m r x y v mi mr (prev mj mx) my (prev rj rv)
  · have rj := h.uniqueSucc mr ij
    subst r
    rw [fn.unique st (prev mj mx) ia mj,fn.unique ff my ib (fn.typed ff ib).1,
      fu.unique rv ((pu _ _).mpr (.inr ⟨rfl,rfl⟩)) (fu.typed rv).1]
    exact l

theorem foldExists (gi : inj g (box w w) (N w)) (nn : N w n) (ff : seq w n f) :
    ∃ r, fold z w g f n r := by
  have : Nonempty V := ⟨z⟩
  have P := h.induct (fun i => sub i n → ∃ r, fold z w g f i r) (by fm)
    (fun _ => ⟨z,h.foldZero g f⟩) (by
      intro i j ni ij ih jn
      have inn := jn i ((ij i).mpr (.inr rfl))
      obtain ⟨b,ib⟩ := fn.val ff inn
      obtain ⟨a,fa⟩ := ih (h.transNat nn _ inn)
      obtain ⟨k,t,ik,st,_,ia,_⟩ := id fa
      obtain ⟨c,l⟩ := h.linkExists gi (fn.typed st ia).2 (fn.typed ff ib).2
      exact ⟨c,h.foldNext gi ni ij ff ib fa l⟩)
  exact P n nn (.refl n)

theorem foldUnique (gi : inj g (box w w) (N w)) (nn : N w n) (ff : seq w n f)
    (fa : fold z w g f n a) (fb : fold z w g f n b) : a = b := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨i,t,ni,st,tz,ta,pt⟩ := fa
  obtain ⟨j,u,nj,su,uz,ub,pu⟩ := fb
  have ij := h.uniqueSucc ni nj
  subst j
  let P := fun m => e m i → ∀ v, G t m v → G u m v
  have inducts := h.induct P (by fm) (by
    intro zi v zv
    exact fn.unique st tz zv zi ▸ uz) (by
      intro m k nm mk ih ki v kv
      have mi := (mk _).mpr (.inr rfl)
      have mn : e m n := by
        rcases (ni _).mp ki with kn|rfl
        · exact h.transNat nn k kn m mi
        · exact mi
      obtain ⟨x,mx⟩ := fn.val st ((ni _).mpr (.inl mn))
      obtain ⟨y,my⟩ := fn.val ff mn
      obtain ⟨r,kr⟩ := fn.val su ki
      have r1 := pt _ _ _ _ _ mn mk mx my kv
      have r2 := pu _ _ _ _ _ mn mk (ih ((ni _).mpr (.inl mn)) _ mx) my kr
      exact h.linkUnique gi r2 r1 ▸ kr)
  have ei := (ni _).mpr (.inr rfl)
  exact fn.unique su (inducts n nn ei a ta) ub ei

end ZF
end IU842
