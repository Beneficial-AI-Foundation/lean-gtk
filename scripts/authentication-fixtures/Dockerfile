# The throwaway system of scripts/test-auth.sh: Debian 13 with its polkit, PAM, message bus and Python, nothing else.
# With --shell the script gives it packages-shell.txt in place of packages.txt: the same with GNOME Shell, Mesa and strace.
# apt checks the signature of Debian on everything. packages.txt pins what is not in the base image.
FROM debian:trixie-slim@sha256:faa19aad47c2bab02ff384beff2e98af8a452d6a089015a639b502e123d48979
COPY packages.txt /packages.txt
RUN apt-get update && apt-get install -y --no-install-recommends $(cat /packages.txt) && rm -rf /var/lib/apt/lists/* \
 && dpkg-query -W -f '${Package}=${Version}\n' | sort > /installed.txt && ! grep -vxFf /installed.txt /packages.txt
